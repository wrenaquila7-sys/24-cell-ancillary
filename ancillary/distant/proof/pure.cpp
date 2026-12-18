// Direct check of Li's raw pure triple. Uses only the upward tensor
// bisection and scratch storage of the volume checker.
#include "cube.cpp"

namespace {
constexpr int d=16;
constexpr I den=I(1000000)<<24;
constexpr I width0=I(1514846)<<24;
struct Pure:Proof {
    bool finish(const Vec& v,Q u,I width){
        if (*max_element(v.begin(),v.end())<=0) return true;
        // Choose an integer vector from a column of the adjugate at the centre.
        int j=0;
        Q c{};
        for(int a=0;a<3;++a)c[a]=2*u[a]+width;
        for(int a=1;a<3;++a) if(abs(c[a])<abs(c[j]))j=a;
        const int b=next1(j),f=next2(j);
        double x=double(c[j])/(2*den),y=double(c[b])/(2*den),z=double(c[f])/(2*den);
        constexpr I r=I(1)<<20;
        Q w{};
        w[j]=I(r*(1-x*x));w[b]=I(r*(x*y-z));w[f]=I(r*(x*z-y));
        for(auto a:w)assert(abs(a)<=2*r);
        // The Gram polynomial is affine. Its degree-elevated Bernstein
        // coefficients are its values at tensor nodes.
        W base=0;array<W,3> m{};
        for(int a=0;a<3;a++){
            W s=W(2)*w[next1(a)]*w[next2(a)];
            base+=W(d)*(W(w[a])*w[a]*den+s*u[a]);
            m[a]=s*width;
        }
        I num=0,div=1,top=0,tdiv=1;
        int h=0;
        for(int a=0;a<=d;++a)for(int e=0;e<=d;++e)for(int g=0;g<=d;++g){
            I q=up(base+m[0]*a+m[1]*e+m[2]*g,d*den);
            I p=v[h++];
            if(p>0){
                if(q>=0)return false;
                if(W(p)*div>W(num)*(-q)) num=p,div=-q;
            }else if(q>0){
                if(!top||W(-p)*tdiv<W(top)*q)top=-p,tdiv=q;
                if(!top)return false;
            }
        }
        assert(num>0);
        return !top || W(num)*tdiv<=W(top)*div;
    }
    bool visit(Vec& v,Q u,I width,int depth){
        if(depth%3==0){
            if(u[0]>u[1] || u[1]>u[2])return true;
            if(++nodes>2000000)return false;
            depmax=max(depmax,depth);
            if(finish(v,u,width)){++leaves;return true;}
            if(depth>=72){
                fprintf(stderr,"unresolved %.14g %.14g %.14g\n",double(u[0])/den,double(u[1])/den,double(u[2])/den);
                return false;
            }
            assert(width%2==0);
            width/=2;
        }
        auto &a=buf[depth][0],&b=buf[depth][1];
        split(v,a,b,depth%3);
        if(!visit(a,u,width,depth+1))return false;
        u[depth%3]+=width;
        return visit(b,u,width,depth+1);
    }
};
}
extern "C" int pure(I* c,int length){
    assert(length==(d+1)*(d+1)*(d+1));
    Pure p;
    p.nets.push_back(Net{0,{d,d,d},0,length});
    Vec v(c,c+length);
    for(auto a:v)assert(abs(a)<(I(1)<<60));
    for(auto &t:p.buf)for(auto &x:t)x.resize(v.size());
    bool ok=p.visit(v,{-den,-den,-den},width0,0);
    fprintf(stderr,"pure success %d angular %lld leaves %lld depth %d\n",int(ok),p.nodes,p.leaves,p.depmax/3);
    return int(ok);
}
