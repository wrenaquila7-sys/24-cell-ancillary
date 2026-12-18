// Optional mixed domain. K=2^32.
// Exact variable-radius bound. C++20. Floating-point computations only suggest
// slopes, vectors, multipliers, or split directions. All pruning uses integers.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <iostream>
#include <vector>
#include <cstdint>
#include <cstdlib>
using namespace std;
using I=int64_t;
using W=__int128_t;
using Vec=vector<I>;
using V=array<I,3>;
constexpr I K=I(1)<<32, D=I(16)<<23, E=I(100)<<14, R=I(1)<<15;
struct A { I a=0; V p{}; }; // scaled by K. Upper affine polynomial in y_i in [-1,1]
using Quad=array<A,10>;
int d,n,B,L,S,vol,ma=0,mu=0,maxtry=30000;
I table[513][5];
int countK; Vec pay; double radius2;
I hcos,eslope; bool mixed=false; double guessH; I upperP,diffP,rate; // rate in thousandths
struct Net {int m;array<int,3> d;int off,len;};
vector<Net> nets;
long long nodes=0, marks=0, passes=0, ang=0, leaves=0, maxnodes=6000000;
static inline I ceildiv(W a, I b){
    // b positive. Truncation toward zero
    return (I)((a+(a>0?b-1:0))/b);
}
static inline I pick(double x){
    if(!(x>0))return 0;
    return (I)min(x+.5,(double)(I(1)<<54));
}
static inline double ratio(I a,I b){return double(a)/b;}
static inline int j(int i){return (i+1)%3;}
static inline int k(int i){return (i+2)%3;}
struct UBox { V c,w; }; // (centre +/- halfwidth)/E
struct Box {
    V c; I w; // angular cosines t_i=(c_i + w*y_i)/D
    V gram; I g0; // exact Gram support (g0 + dot(gram,t))/R^2
    Quad q;
    int tries,trylim;
    double wt;
    // Use one rank-one PSD test adapted to the centre. The vector is arbitrary.
    // Row labels are opposite corresponding cosines.
    void setup(){
        int i=0;for(int a=1;a<3;a++)if(abs(c[a])<abs(c[i]))i=a;
        double x=ratio(c[i],D),y=ratio(c[j(i)],D),z=ratio(c[k(i)],D);
        V v{};
        v[i]=I(R*(1-x*x));v[j(i)]=I(R*(x*y-z));v[k(i)]=I(R*(x*z-y));
        g0=0;
        for(int a=0;a<3;a++){
            assert(abs(v[a])<=2*R);
            gram[a]=2*v[j(a)]*v[k(a)];g0+=v[a]*v[a];
        }
        wt=ratio(w,D); tries=0;
    }
    bool impossible() const {
        W h=W(g0)*D;
        for(int i=0;i<3;i++)h+=W(gram[i])*c[i]+W(abs(gram[i]))*w;
        return h<0;
    }
    // Add m * (g0 + dot(gram,t))/R^2 to the upper polynomial, m >= 0 in K units.
    void addgram(A &p,I m) const{
        W h=W(g0)*D;
        for(int i=0;i<3;i++){
            p.p[i]+=ceildiv(W(m)*gram[i]*w,R*R*D);
            h+=W(gram[i])*c[i];
        }
        // y_i may be negative. Pay one unit in the intercept for
        // each of the three directed roundings of a slope above.
        p.a+=ceildiv(h*m,R*R*D)+3;
    }
    void addcap(Quad &b,int i,I m) const{
        // m * (.5 + .025 (u_j+u_k) - (rate/100000.) u_j*u_k - t_i), m>=0
        // The slope of y_i below is rounded up. Its sign costs at most one unit.
        if(mixed && i!=2){
            b[0].a+=ceildiv(W(m)*hcos,100000000)+ceildiv(-W(m)*c[i],D)+1;
            b[0].p[i]+=ceildiv(-W(m)*w,D);
            b[1+(1-i)].a+=ceildiv(W(m)*eslope,100000000);
            return;
        }
        b[0].a+=ceildiv(W(m)*(D/2-c[i]),D)+1;
        b[0].p[i]+=ceildiv(-W(m)*w,D);
        b[1+j(i)].a+=ceildiv(m,40);
        b[1+k(i)].a+=ceildiv(m,40);
        b[7+i].a+=ceildiv(-W(m)*rate,100000);
    }
    void addlens(Quad &b,int i,int h) const{
        if(!h)return;
        assert(h>0 && h<=512 && c[i]>=w);
        const I *v=table[h];
        // t_i is nonnegative here, but y_i may have either sign.
        b[0].a+=v[0]+ceildiv(W(v[1])*c[i],D)+1;
        b[0].p[i]+=ceildiv(W(v[1])*w,D);
        b[1+j(i)].a+=v[2];b[1+k(i)].a+=v[2];
        b[4+j(i)].a+=v[3];b[4+k(i)].a+=v[3];
        b[7+i].a+=v[4];
    }
    // Largest possible cap in this box, by monotonicity. Numerator over 100000000 E^2.
    static W maxcap(const UBox& u,int i){
        I a=u.c[j(i)]+u.w[j(i)],b=u.c[k(i)]+u.w[k(i)];
        if(mixed && i!=2)return W(hcos)*E*E+W(eslope)*E*(a+b);
        return W(1000)*(50000*E*E+2500*E*(a+b)-rate*a*b);
    }
    // For each of eight angular corners compute a quadratic in marks.
    // All its degree-(2,2,2) Bernstein values must be <=0. Return false if unresolved.
    static bool bound(const Quad &b,const UBox &u){
        // use shortened tests at mark corners then all indices
        for(int ix=0;ix<8;ix++){
            I a[10];
            for(int l=0;l<10;l++){
                W t=b[l].a;
                for(int i=0;i<3;i++)t+=ix>>i&1 ? b[l].p[i]:-b[l].p[i];
                assert(t<(W(1)<<62)&&t>-(W(1)<<62));a[l]=(I)t;
            }
            // q(c+w*z) = A + L_i*z_i + B_i*z_i^2 + C_i*z_j*z_k, z_i in [-1,1]
            W A0=W(a[0])*E*E, lin[3],sq[3],mix[3];
            for(int i=0;i<3;i++){
                A0+=W(a[1+i])*E*u.c[i]+W(a[4+i])*u.c[i]*u.c[i]+W(a[7+i])*u.c[j(i)]*u.c[k(i)];
                lin[i]=u.w[i]*(W(a[1+i])*E+2*W(a[4+i])*u.c[i]+W(a[7+j(i)])*u.c[k(i)]+W(a[7+k(i)])*u.c[j(i)]);
                sq[i]=W(a[4+i])*u.w[i]*u.w[i];
                mix[i]=W(a[7+i])*u.w[j(i)]*u.w[k(i)];
            }
            if(A0>0)return false;
            auto mag=[](W x){return x>0?x:-x;};
            W ub=A0;
            for(int i=0;i<3;i++)ub+=max(sq[i]+mag(lin[i]),-sq[i])+mag(mix[i]);
            if(ub<=0)continue;
            // z has Bernstein values -1,0,1 and z^2 has 1,-1,1.
            for(int x:{1,-1,0})for(int y:{1,-1,0}){
                W val=A0+lin[0]*x+lin[1]*y+sq[0]*(x?1:-1)+sq[1]*(y?1:-1)+mix[2]*x*y;
                if(val+max(-sq[2],sq[2]+mag(lin[2]+mix[0]*y+mix[1]*x))>0)return false;
            }
        }
        return true;
    }
    // Choose multipliers at mark centre. Quality affects runtime only.
    bool test(const UBox &u,int depth){
        marks++;
        mu=max(mu,depth);
        if(++tries>trylim)return false;
        double centre[3],cap[3],lo[3],hi[3],z[3];
        for(int i=0;i<3;i++){
            if(W(maxcap(u,i))*D<W(c[i]-w)*100000000*E*E)return true;
            centre[i]=ratio(c[i],D);lo[i]=centre[i]-wt;hi[i]=centre[i]+wt;z[i]=ratio(u.c[i],E);
        }
        double p[3],l[3],gg[3],rhs=(double)g0;
        for(int i=0;i<3;i++){
            double a=z[j(i)],b=z[k(i)];
            cap[i]=mixed&&i!=2?(hcos+eslope*(a+b))/1e8:.5+.025*(a+b)-(rate/100000.)*a*b;
            p[i]=q[0].p[i];
            for(int h=0;h<3;h++){
                p[i]+=z[h]*q[1+h].p[i]+z[h]*z[h]*q[4+h].p[i]+z[j(h)]*z[k(h)]*q[7+h].p[i];
            }
            gg[i]=gram[i]*wt;rhs+=gram[i]*centre[i];
            l[i]=max(-1.,min(1.,(cap[i]-centre[i])/wt));
        }
        auto bestgram=[&](){
            double lam=0,best=1e300;
            for(int h=-1;h<3;h++){
                if(h>=0&&gg[h]==0)continue;
                double t=h<0?0:-p[h]/gg[h];if(t<0)continue;
                double val=rhs*t;
                for(int i=0;i<3;i++)val+=max(-(p[i]+gg[i]*t),l[i]*(p[i]+gg[i]*t));
                if(val<best)best=val,lam=t;
            }
            return lam;
        };
        double lam=bestgram();
        Quad b=q;
        if(!mixed){
            const bool early=(radius2==1.5876);
            const double j0=early?1.1115:1.099503, j1=early?.5754:.602986;
            const double ww=early?6.59858:2.61799*radius2*radius2;
            for(int i=0;i<3;i++)if(lo[i]>=0 && hi[i]>2/radius2-1){
                double v=z[j(i)],r=z[k(i)];
                double constpart=(2+(v+r)/10+((v+r)*(v+r)+(guessH)*(v-r)*(v-r))/800)/radius2-1;
                double t=max(lo[i],min(hi[i],cap[i]));
                double w0=max(0.,t-constpart),a=w0/(j0+j1*(t-w0/4));
                double bestslope=(p[i]+lam*gg[i])/(K*wt);
                if(bestslope<ww*a*a){
                    double pref=sqrt(max(bestslope,0.)/ww);
                    pref*=1+.15*pref;
                    double wl=max(0.,lo[i]-constpart);
                    a=min(a,max(pref,wl/(j0+j1*(lo[i]-wl/4))));
                }
                int h=clamp(int(a*2048+.5),0,512);
                addlens(b,i,h);
                p[i]+=table[h][1]*wt;
            }
            lam=bestgram();
        }
        addgram(b[0],pick(lam*R*R));
        double direction[3]={0,0,0};
        for(int i=0;i<3;i++){
            double x=ratio(u.c[j(i)]-u.w[j(i)],E),y=ratio(u.c[k(i)]-u.w[k(i)],E);
            if((mixed&&i!=2?(hcos+eslope*(x+y))/1e8:.5+.025*(x+y)-(rate/100000.)*x*y)>hi[i])continue;
            I coeff=pick((p[i]+lam*gg[i])/wt);
            if(cap[i]>hi[i]){
                // Estimate a multiplier from the two mark slopes when the centre exceeds the cap.
                double x0=0;
                for(int r0:{j(i),k(i)}){
                    double der=b[1+r0].a+2*z[r0]*b[4+r0].a+z[j(r0)]*b[7+k(r0)].a+z[k(r0)]*b[7+j(r0)].a;
                    if(mixed&&i!=2&&r0==2)continue;
                    double bound=-der/(mixed&&i!=2?eslope/1e8:.025-(rate/100000.)*z[3-i-r0]);
                    x0=max(x0,bound);
                }
                coeff=min(coeff,pick(x0));
            }
            addcap(b,i,coeff);
            direction[j(i)]+=coeff;direction[k(i)]+=coeff;
        }
        if(bound(b,u))return true;
        if(depth>=50||tries>=trylim)return false;
        int a=0;double best=0;
        for(int i=0;i<3;i++){
            double h=u.w[i]*(1+min(48.,direction[i]/K*9.));
            if(h>best&&u.w[i]>1&&u.w[i]%2==0)best=h,a=i;
        }
        if(!best)return false;
        UBox v=u;assert(v.w[a]>1&&v.w[a]%2==0);v.w[a]/=2;
        // Try the half with the larger provisional upper estimate first.
        double diff=b[1+a].a+2*z[a]*b[4+a].a+z[j(a)]*b[7+k(a)].a+z[k(a)]*b[7+j(a)].a;
        int sign=diff>0?1:-1;
        v.c[a]+=sign*v.w[a];
        if(!test(v,depth+1))return false;
        v.c[a]-=2*sign*v.w[a];return test(v,depth+1);
    }
};
static inline I step(I a,I b){return (a+b+1)>>1;}
// Individual tensor nets of different degrees.
void envelope(A& a,const I *p,const Net &b){
    auto deg=b.d;
    int stride[3]={(deg[1]+1)*(deg[2]+1),deg[2]+1,1},mid=0;
    for(int l=0;l<3;l++)mid+=stride[l]*(deg[l]/2);
    V slope{};
    for(int l=0;l<3;l++)if(deg[l]){
        int z=mid-stride[l]*(deg[l]/2);
        slope[l]=(p[z+deg[l]*stride[l]]-p[z])/2;
    }
    I mx=-(1LL<<61);
    int mul=1;
    for(int i=0;i<3;i++)if(deg[i])mul*=deg[i];
    W high=-(W(1)<<120);
    int h=0;
    for(int i=0;i<=deg[0];i++)for(int r=0;r<=deg[1];r++){
        W base=0;
        if(deg[0])base+=W(2*i-deg[0])*(mul/deg[0])*slope[0];
        if(deg[1])base+=W(2*r-deg[1])*(mul/deg[1])*slope[1];
        W change=deg[2]?W(mul/deg[2])*slope[2]:0;
        for(int l=0;l<=deg[2];l++)high=max(high,W(p[h++])*mul-base-(2*l-deg[2])*change);
    }
    assert(h==b.len);
    mx=ceildiv(high,mul);
    a.a+=mx;
    for(int i=0;i<3;i++)a.p[i]+=slope[i];
}
void split(Vec& p,Vec& a,Vec& b,int axis){
    for(auto &net:nets){
        auto e=net.d;
        int l=e[axis]+1,w=axis==0?(e[1]+1)*(e[2]+1):axis==1?e[2]+1:1;
        for(int start=net.off;start<net.off+net.len;start+=l*w){
            I *v=p.data()+start;
            for(int r=0;r<l;r++){
                int last=w*(l-1-r);
                copy(v,v+w,a.begin()+start+r*w);
                copy(v+last,v+last+w,b.begin()+start+last);
                for(int k0=0;k0<last;k0++)v[k0]=step(v[k0],v[k0+w]);
            }
        }
    }
}
Vec work[70][2];
bool tree(Vec &v,V c,I w,int dep){
    if(dep%3==0){
        if(c[0]>c[1]||(!mixed&&c[1]>c[2]))return true;
        ++nodes;ma=max(ma,dep);
        if(nodes%25000==0)cerr<<"nodes "<<nodes<<" mark tests "<<marks<<" dep "<<ma<<" now "<<dep<<" t "<<ratio(c[0],D)<<" "<<ratio(c[1],D)<<" "<<ratio(c[2],D)<<"\n";
        if(nodes>maxnodes)return false;
        Box b;b.c=c;b.w=w;b.setup();b.trylim=min(maxtry,dep<=15?7:dep<=18?25:dep<=21?100:dep<=24?400:dep<=27?900:dep<=30?2400:dep<=33?5000:maxtry);
        if(c[0]+c[1]+c[2]+3*w < -3*D/2 || b.impossible())return true;
        ang++;
        b.q={};
        for(auto &z:nets)envelope(b.q[z.m],v.data()+z.off,z);
        bool ok=true;
        int tl=b.trylim;
        // The Python checker supplies upper debits indexed by distance from .5.
        I need=0;
        for(int i=0;i<3;i++)need+=max<I>(0,abs(D/2-c[i])-w);
        I idx=max<I>(0,countK-50000*need/D);
        assert(idx<=countK);
        if(!mixed)b.q[0].a+=pay[idx];
        {
            I h=upperP/2;
            UBox u{{h,h,h},{h,h,h}};if(mixed)u.c[2]=u.w[2]=0;
            if(dep>=18 && dep<=27){
                for(int mask:{0,7,1,2,4,3,5,6}){
                    UBox a=u;
                    for(int i=0;i<3;i++){
                        a.c[i]+=((mask>>i)&1)?a.w[i]:-a.w[i];a.w[i]=0;
                    }
                    b.tries=0;
                    if(!b.test(a,0)){ok=false;break;}
                }
            }
            b.tries=0;b.trylim=tl;
            if(ok&&!b.test(u,0)){ok=false;if(dep>=60)cerr<<"tries "<<b.tries<<" limit "<<tl<<"\n";}
            
            if(!ok&&dep>=60)cerr<<" mark centre "<<ratio(u.c[0],E)<<" "<<ratio(u.c[1],E)<<" "<<ratio(u.c[2],E)<<"\n";
        }
        if(ok){passes++;return true;}
        if(dep>=60){cerr<<"unresolved "<<ratio(c[0],D)<<" "<<ratio(c[1],D)<<" "<<ratio(c[2],D)<<"\n";return false;}
    }
    int i=dep%3;
    if(i==0){assert(w>1&&w%2==0);w/=2;}
    auto &l=work[dep][0],&r=work[dep][1];
    split(v,l,r,i);
    c[i]-=w;if(!tree(l,c,w,dep+1))return false;
    c[i]+=2*w;return tree(r,c,w,dep+1);
}
int main(int argc,char **argv){
    ios::sync_with_stdio(false);
    if(argc>1)maxtry=atoi(argv[1]);
    if(argc>2)maxnodes=atoll(argv[2]);
    I kk;int pm;
    if(!(cin>>d>>pm>>rate>>kk>>vol)||d<2||d>18||K!=kk||pm<100||pm>450||rate<280||rate>355||(vol!=1&&vol!=2))return 2;
    if(!(cin>>countK>>radius2)||countK<1||countK>17000||!(radius2>=1.50&&radius2<=1.67))return 2;
    if(!(cin>>hcos>>eslope)||hcos<0||hcos>70000000||eslope<0||eslope>3000000)return 2;
    mixed=(hcos>0);
    pay.resize(countK+1);
    guessH=(1.5+pm*.0005-rate*pm*pm*1e-9)/(.5-pm*.0005+rate*pm*pm*1e-9); upperP=pm*(E/100);assert(upperP%2==0);
    for(auto &row:table)for(auto &t:row)if(!(cin>>t)||t>K*2||t<-K*2)return 2;
    for(I &t:pay)if(!(cin>>t)||t>K||t<0)return 2;
    Vec v;
    int left;cin>>left;
    W high=0;
    while(left>0){
        Net z{};z.off=int(v.size());cin>>z.m;assert(z.m>=0&&z.m<10);
        z.len=1;for(int &x:z.d){cin>>x;assert(x>=0&&x<=36);z.len*=x+1;}
        left-=4+z.len;assert(left>=0);nets.push_back(z);
        I mx=0;
        for(int i=0;i<z.len;i++){
            I x;cin>>x;assert(cin && x>-(1LL<<56) && x<(1LL<<56));
            mx=max(mx,abs(x));v.push_back(x);
        }
        high+=mx;
    }
    assert(left==0 && high<(W(1)<<57) && !v.empty());
    for(auto &row:work)for(auto &h:row)h.resize(v.size());
    I c=-3*(D/16),w=13*(D/16);
    if(pm>300){c=-11*(D/64);w=53*(D/64);} if(pm>400||mixed){c=-5*(D/32);w=27*(D/32);}
    bool ok=tree(v,{c,c,c},w,0);
    cout<<(ok?"PASS":"INCOMPLETE")<<" angular nodes "<<nodes<<" in "<<ang<<" passed "<<passes<<" maxdepth "<<ma/3<<" mark tests "<<marks<<" markdepth "<<mu<<"\n";
    return ok?0:1;
}
