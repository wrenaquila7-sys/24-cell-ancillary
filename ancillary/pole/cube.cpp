// Exact upper bounds on a three-cosine row. Compile as C++20 (signed right shift).
#include <array>
#include <cmath>
#include <numeric>
#include <vector>
#include <cassert>
#include <algorithm>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
using namespace std;
using I=int64_t;
using W=__int128_t;
using Q=array<I,3>;
constexpr I K=I(1)<<33, L=I(10000000)<<24;
inline I up(W a,I b){assert(b>0);W t=(a+(a>0?b-1:0))/b;assert(-W(1LL<<62)<t&&t<(W(1)<<62));return I(t);}
// Normalized expectation over the triangle, folded into the radial coefficients.
// b: (00,11,22,01,02,12) upper Bernstein coefficients of 1-q/(16/9).
extern "C" I integrate(I *b,I *coeff,int n){
    assert(0<n&&n<=25);
    for(int l=0;l<6;l++)assert(b[l]>=0&&b[l]<=2*K);
    I a[52][52]{};a[0][0]=K;
    W result=0;
    for(int p=0;p<=n;p++){
        int m=2*p;
        W sum=0;
        // descending total i+j prevents overwriting inputs of lower total
        for(int r=m;r>=0;r--)for(int i=0;i<=r;i++){
            int j=r-i,k=m-r;
            W t=0;
            if(i>=2)t+=W(b[0])*a[i-2][j]*i*(i-1);
            if(j>=2)t+=W(b[1])*a[i][j-2]*j*(j-1);
            if(k>=2)t+=W(b[2])*a[i][j]*k*(k-1);
            if(i&&j)t+=W(b[3])*a[i-1][j-1]*2*i*j;
            if(i&&k)t+=W(b[4])*a[i-1][j]*2*i*k;
            if(j&&k)t+=W(b[5])*a[i][j-1]*2*j*k;
            if(p)a[i][j]=up(t,K*m*(m-1));
            assert(0<=a[i][j]&&a[i][j]<=(K<<p));
            sum+=a[i][j];
        }
        assert(0<=coeff[p]&&coeff[p]<=K);
        result+=W(coeff[p])*up(sum,(m+1)*(m+2)/2);
    }
    return up(result,K);
}
using A=array<I,8>; // upper corner values of a trilinear majorant
using Vec=vector<I>;
struct Net {int m;array<int,3> d;int off,len;};
constexpr int NLINE=2801;
inline int next1(int i){return (i+1)%3;}
inline int next2(int i){return (i+2)%3;}
inline I avg(I a,I b){return (a+b+1)>>1;}
inline I sel(I a,I b,I x,I d){return up(W(a)*(d-x)+W(b)*x,d);}
inline int bit(int k,int j){return (k>>j)&1;}
inline I pick(double m){return m>0?I(min(m+.5,double(1LL<<48))):0;}
static inline int index2(int a,int b){
    // lower triangle, row b when a<=b
    if(a>b)swap(a,b);
    return b*(b+1)/2+a;
}
struct Simplex {
    A mat[10];
    Q cap[4]; // upper separations minus angular lower endpoints
    A& at(int i,int j){return mat[index2(i,j)];}
    // Replace vertex i by ((d-x)*v_i+x*v_j)/d. Also propagate the affine cap inequalities.
    void replace(int i,int j,I x,I d){
        assert(x>=0 && x<=d && d>0);
        for(int k=0;k<3;k++)cap[i][k]=sel(cap[i][k],cap[j][k],x,d);
        for(int g=0;g<8;g++){
            I f=sel(at(i,i)[g],at(i,j)[g],x,d);
            for(int h=0;h<4;h++)if(h!=i)at(i,h)[g]=sel(at(i,h)[g],at(j,h)[g],x,d);
            at(i,i)[g]=sel(f,at(i,j)[g],x,d);
        }
    }
};
struct Proof {
    vector<Net> nets;
    Vec buf[73][2];
    I *tans,lambda,C,CAP,base,PBASE,extra,cut,loss,flat,charge0,recover;
    const I *mixed;
    int pole;
    int count;
    bool pushed(int i,int l)const{
        return i && i<count && i!=l+1;
    }
    I (*triple)(I,I,I,I);
    long long nodes=0,marks=0,charges=0,leaves=0;
    int depmax=0,markmax=0,budget=0,limit,marklimit;
    // Angular data for current box
    Q lo;
    I w;
    A gram;
    bool setup(){
        Q c{};for(int i=0;i<3;i++)c[i]=2*lo[i]+w;
        int i=0;for(int j=1;j<3;j++)if(abs(c[j])<abs(c[i]))i=j;
        double x=double(c[i])/(2*L),y=double(c[next1(i)])/(2*L),z=double(c[next2(i)])/(2*L);
        constexpr I r=1<<15;
        Q v{};v[i]=I(r*(1-x*x));v[next1(i)]=I(r*(x*y-z));v[next2(i)]=I(r*(x*z-y));
        for(I a:v)assert(abs(a)<=2*r);
        bool hit=false;
        for(int g=0;g<8;g++){
            W a=0;
            for(int j=0;j<3;j++)a+=W(v[j])*v[j]*L+W(2)*v[next1(j)]*v[next2(j)]*(lo[j]+bit(g,j)*w);
            gram[g]=up(a,L);
            if(gram[g]>=0)hit=true;
        }
        return hit;
    }
    // Is there a nonnegative Gram multiplier valid for all corners?
    bool good(const A& p)const{
        I num=0,den=1;
        for(int g=0;g<8;g++)if(p[g]>0){
            if(gram[g]>=0)return false;
            if(W(p[g])*den>-W(num)*gram[g])num=p[g],den=-gram[g];
        }
        if(num)for(int g=0;g<8;g++)if(gram[g]>0 && W(p[g])*den+W(gram[g])*num>0)return false;
        return true;
    }
    // Pick an angular cap multiplier at this mark vertex. Only used for suggestions.
    Q suggest(const A& a,const Q& cap)const{
        double p[3]{},g[3]{},g0=0,r[3];
        for(int v=0;v<8;v++){
            g0+=gram[v]/8.;
            for(int j=0;j<3;j++){
                double s=bit(v,j)?.25:-.25;
                g[j]+=s*gram[v];p[j]+=s*a[v];
            }
        }
        for(int j=0;j<3;j++)r[j]=min(1.,double(cap[j])/w);
        double best=1e150,mu=0;
        for(int j=-1;j<3;j++){
            if(j>=0&&g[j]==0)continue;
            double t=j<0?0:-p[j]/g[j];if(t<0)continue;
            double h=t*g0;
            for(int l=0;l<3;l++){double f=p[l]+t*g[l];h+=max(-.5*f,(r[l]-.5)*f);}
            if(h<best)mu=t,best=h;
        }
        Q beta{};
        for(int j=0;j<3;j++)if(cap[j]<=w)beta[j]=pick((p[j]+mu*g[j])*L/w);
        return beta;
    }
    bool adjusted(const A& p,const Q& x,const Q& y,const Q& a,const Q& b)const{
        // For i,j, add half beta_i cap_j and half beta_j cap_i.
        A t{};
        W s=0;
        for(int l=0;l<3;l++)s+=W(a[l])*y[l]+W(b[l])*x[l];
        for(int g=0;g<8;g++){
            W h=s;
            for(int l=0;l<3;l++)if(bit(g,l))h-=W(a[l]+b[l])*w;
            t[g]=p[g]+up(h,2*L);
        }
        return good(t);
    }
    bool test(Simplex& u,int dep){
        ++marks;
        if(--budget<0||dep>=45)return false;
        markmax=max(dep,markmax);
        // Clip on the angular lower endpoints. Discard if an affine upper bound
        // is strictly negative throughout, or <=0 except for a zero face.
        for(int l=0;l<3;l++)if(lo[l]>L/2){
            int i=0,j=0;
            for(int h=1;h<4;h++){
                if(u.cap[h][l]<u.cap[i][l])i=h;
                if(u.cap[h][l]>u.cap[j][l])j=h;
            }
            I x=-u.cap[i][l],y=u.cap[j][l];
            if(y<0)return true;
            if(x>0){
                if(!y){u.replace(i,j,1,1);return test(u,dep+1);}
                Simplex v=u;
                u.replace(i,j,x,x+y);
                if(!test(u,dep+1))return false;
                v.replace(j,i,y,x+y);
                return test(v,dep+1);
            }
        }
        Q beta[4]{};
        bool active=false;
        for(int l=0;l<3;l++)for(int i=0;i<4;i++)if(u.cap[i][l]<w)active=true;
        for(int i=0;i<4;i++){
            const A& p=u.at(i,i);
            if(active){
                Q cp=u.cap[i];
                for(int l=0;l<3;l++)if(cp[l]==w){
                    bool use=false;
                    for(int j=0;j<4;j++)if(u.cap[j][l]<w)use=true;
                    if(!use)cp[l]++;
                }
                beta[i]=suggest(p,cp);
                if(!adjusted(p,u.cap[i],u.cap[i],beta[i],beta[i])){
                    if(!good(p))return false;
                    beta[i]={};
                }
            }else if(!good(p))return false;
        }
        I longest=-1;
        int ii=-1,jj=-1;
        for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
            auto &p=u.at(i,j);
            bool ok=(beta[i]==Q{} && beta[j]==Q{})?good(p):adjusted(p,u.cap[i],u.cap[j],beta[i],beta[j]);
            if(!ok){
                I len=0;
                for(int k=0;k<3;k++)len=max(len,abs(u.cap[i][k]-u.cap[j][k]));
                if(len>longest){ii=i;jj=j;longest=len;}
            }
        }
        if(ii>=0){
            // Split wherever any angular cap starts to bind, so its
            // multiplier is zero throughout the unrestricted child.
            I x=1,d=2;
            for(int l=0;l<3;l++)if(lo[l]+w>L/2){
                int low=0,high=0;
                for(int h=1;h<4;h++){
                    if(u.cap[h][l]<u.cap[low][l])low=h;
                    if(u.cap[h][l]>u.cap[high][l])high=h;
                }
                I r=w-u.cap[low][l],s=u.cap[high][l]-w;
                if(r>0&&s>0){ii=low;jj=high;x=r;d=r+s;break;}
            }
            Simplex v=u;
            u.replace(ii,jj,x,d);
            if(!test(u,dep+1))return false;
            v.replace(jj,ii,d-x,d);
            return test(v,dep+1);
        }
        return true;
    }
    // Affine upper envelope using first differences across the centre. Exact intercept.
    void envelope(A& a,const I *p,const Net &b)const{
        auto d=b.d;
        int stride[3]={(d[1]+1)*(d[2]+1),d[2]+1,1},mid=0;
        for(int l=0;l<3;l++)mid+=stride[l]*(d[l]/2);
        Q step{};
        for(int l=0;l<3;l++)if(d[l]){
            int z=mid-stride[l]*(d[l]/2);step[l]=(p[z+d[l]*stride[l]]-p[z])/d[l];
        }
        I mx=-(1LL<<61);
        int h=0;
        for(int i=0;i<=d[0];i++)for(int j=0;j<=d[1];j++){
            I t=i*step[0]+j*step[1];
            for(int k=0;k<=d[2];k++,t+=step[2])mx=max(mx,p[h++]-t);
        }
        assert(h==b.len);
        for(int g=0;g<8;g++){
            I v=mx;
            for(int l=0;l<3;l++)if(bit(g,l))v+=step[l]*d[l];
            a[g]+=v;
        }
    }
    bool done(const Vec &p,int dep){
        if(lo[0]+lo[1]+lo[2]+3*w < -3*L/2 || !setup())return true;
        A a[10]{};
        for(auto &b:nets)envelope(a[b.m],p.data()+b.off,b);
        Simplex u{};
        for(int i=0;i<4;i++)for(int l=0;l<3;l++){
            bool m=pole && l!=2;
            u.cap[i][l]=(m?base:L/2)-lo[l]+(pushed(i,l)?(m?extra:CAP):0);
        }
        I y[3][2][2]{},pen[3]{};
        for(int l=0;l<3-pole;l++){
            I left=lo[l],right=left+w;
            I idx=max<I>(0,((left+right)*2048+L/2)/L);
            assert(idx<NLINE);
            for(int f=0;f<2;f++){
                const I *line=tans+2*(f*NLINE+idx);
                for(int k=0;k<2;k++){
                    I t=left+k*w;
                    y[l][f][k]=line[0]+up(W(line[1])*t,L)+up(W(lambda)*max<I>(0,t-L/2),L);
                }
            }
            pen[l]=pole ? flat : up(W(loss)*clamp<I>(5*(right-cut),0,6*L/5),L);
        }
        bool active=!pole && (lo[0]+lo[1]+lo[2]+3*w>charge0);
        I mixed_cost=0;
        if(pole){
            I d=charge0;
            for(int j=0;j<3;j++)d-=max<I>(0,(j==2?L/2:PBASE)-lo[j]-w);
            int index=(d<=0)?0:int(up(W(d)*100000,2*L));
            assert(0<=index&&index<=15000);
            mixed_cost=mixed[index];
            assert(0<=mixed_cost&&mixed_cost<K);
            if(mixed_cost)++charges;
        }else if(active)++charges;
        else { // No inner triple in this angular box. Remove the mixed-height allowance.
            for(int m=7;m<=9;m++)for(I &value:a[m]) value-=recover;
        }
        for(int g=0;g<8;g++){
            Q x{};for(int l=0;l<3;l++)x[l]=lo[l]+bit(g,l)*w;
            I val[4]{};
            for(int i=0;i<4;i++){
                val[i]=mixed_cost;
                if(active){
                    int j=i?i-1:0;
                    val[i]=triple(x[next1(j)],x[next2(j)],x[j],i!=0);
                    assert(val[i]>=0&&val[i]<K);
                }
                for(int l=0;l<3-pole;l++)val[i]+=y[l][pushed(i,l)][bit(g,l)];
            }
            for(int i=0;i<4;i++)for(int j=i;j<4;j++){
                // In the pole row the u2 coefficients vanish, vertex 3 duplicates 0.
                I v=2*a[0][g]+val[i]+val[j];
                if(i)v+=a[i][g];
                if(j)v+=a[j][g];
                if(i&&j)v+=(i==j?2*a[3+i][g]:a[12-i-j][g]);
                for(int l=0;l<3-pole;l++)if(pushed(i,l)!=pushed(j,l))v+=pen[l];
                u.at(i,j)[g]=(v+1)>>1;
            }
        }
        budget=min(marklimit,dep<18?10:dep<21?40:dep<24?180:dep<27?700:marklimit);
        return test(u,0);
    }
    void split(Vec& p,Vec& a,Vec& b,int axis){
        for(auto &net:nets){
            auto d=net.d;
            int n=d[axis]+1,w=axis==0?(d[1]+1)*(d[2]+1):axis==1?d[2]+1:1;
            for(int start=net.off;start<net.off+net.len;start+=n*w){
                I *v=p.data()+start;
                for(int j=0;j<n;j++){
                    int last=w*(n-1-j);
                    copy(v,v+w,a.begin()+start+j*w);
                    copy(v+last,v+last+w,b.begin()+start+last);
                    for(int k=0;k<last;k++)v[k]=avg(v[k],v[k+w]);
                }
            }
        }
    }
    bool tree(Vec& v,Q l,I width,int dep){
        if(dep%3==0){
            if(l[0]>l[1]||(!pole && l[1]>l[2]))return true;
            depmax=max(depmax,dep);
            if(++nodes>limit)return false;
            if(nodes%250000==0)fprintf(stderr,"angular %lld mark tests %lld charges %lld depth %d at %.7f %.7f %.7f\n",nodes,marks,charges,depmax/3,double(l[0])/L,double(l[1])/L,double(l[2])/L);
            lo=l;w=width;
            if(done(v,dep)){++leaves;return true;}
            if(dep>=69){
                fprintf(stderr,"UNRESOLVED %.13f %.13f %.13f budget %d\n",double(l[0])/L,double(l[1])/L,double(l[2])/L,budget);
                return false;
            }
        }
        int axis=dep%3;
        if(!axis){assert(width>0&&width%2==0);width/=2;}
        auto &a=buf[dep][0],&b=buf[dep][1];
        split(v,a,b,axis);
        if(!tree(a,l,width,dep+1))return false;
        l[axis]+=width;
        return tree(b,l,width,dep+1);
    }
};
extern "C" int run(I *raw,int length,I *lines,I *par,I *mixed,I (*fn)(I,I,I,I),int limit,int marklimit){
    Proof r;
    I lam=par[0];r.pole=int(par[1]);r.count=4-r.pole;
    r.C=par[2];r.CAP=par[3];r.base=par[4];r.extra=par[5];r.PBASE=par[6];
    r.cut=par[7];r.loss=par[8];r.flat=par[9];r.charge0=par[10];
    r.mixed=mixed;r.recover=par[11];assert(r.recover>=0&&r.recover<K);
    assert((r.pole==0||r.pole==1)&&r.C>=L/2&&r.C<=2*L/3&&r.CAP>=0&&r.CAP<L/10);
    assert(r.base>0&&r.base<L&&r.extra>0&&r.extra<L/10&&r.PBASE>0&&r.PBASE<L);
    assert(r.cut>=0&&r.cut<L/2&&r.loss>=0&&r.loss<K&&r.flat>=0&&r.flat<K);
    assert(0<r.charge0&&r.charge0<2*L);
    r.triple=fn;r.lambda=lam;r.tans=lines;r.limit=limit;r.marklimit=marklimit;
    assert(lam>=0 && lam<=4*K);
    for(int i=0;i<4*NLINE;i++)assert(abs(lines[i])<=K*2);
    Vec v;
    W total=0;
    for(int i=0;i<length;){
        assert(i+4<=length && raw[i]>=0 && raw[i]<10);
        Net b{};b.off=int(v.size());b.m=int(raw[i++]);b.len=1;
        for(int j=0;j<3;j++){
            assert(raw[i]>=0&&raw[i]<=40);
            b.d[j]=int(raw[i++]);b.len*=1+b.d[j];
        }
        assert(i+b.len<=length);r.nets.push_back(b);
        I high=0;
        for(int k=0;k<b.len;k++){
            I x=raw[i++];v.push_back(x);high=max(high,abs(x));
        }
        total+=high;
    }
    assert(total<(W(1)<<56));
    for(auto &a:r.buf)for(auto &p:a)p.resize(v.size());
    bool ans=r.tree(v,{-L,-L,-L},L+r.C,0);
    fprintf(stderr,"success %d angular %lld mark tests %lld charges %lld leaves %lld depths %d %d\n",int(ans),r.nodes,r.marks,r.charges,r.leaves,r.depmax/3,r.markmax);
    return ans;
}
