"""Exact simplex Bernstein positivity tests used to speed up the upper triple check."""
from poly24 import X,Y,Z,G,permute,P,Rat as F,bigint
from math import factorial as fac,comb
from functools import lru_cache

def simplex(p):
    # move x,y,z to .515-.386(a,b,c), a+b+c<=1.
    for _ in range(3):
        out=P()
        for (i,j,k),v in p.items():
            for t in range(i+1):
                ix=(j,k,t)
                out[ix]=out.get(ix,0)+v*comb(i,t)*F('0.515')**(i-t)*F('-.386')**t
        p=out
    return bigint(p)[0]
def verify(p):
    q=simplex(p)
    n=max(map(sum,q))
    for d in (n,2*n,3*n):
        worst=0
        # Positive coefficients after homogenization on (a,b,c,1-a-b-c).
        out={}
        for (i,j,k),v in q.items():
            m=d-i-j-k
            if not v:continue
            for a in range(m+1):
                for b in range(m-a+1):
                    for c in range(m-a-b+1):
                        ix=(i+a,j+b,k+c)
                        out[ix]=out.get(ix,0)+v*(fac(m)//(fac(a)*fac(b)*fac(c)*fac(m-a-b-c)))
        if len(out)==comb(d+3,3) and min(out.values())>0:return d
        print('need higher',n,d,min(out.values()))
    raise ArithmeticError('sign')
@lru_cache(None)
def convex(s):
    for a,b,c in [(1,1,1),(s,1,1),(1,1,s)]:
        x,y,z=X,Y,Z
        p=(1-z*z)*a+(y*z-x)*b+(x*z-y)*c
        q=(y*z-x)*a+(1-y*y)*b+(x*y-z)*c
        r=(x*z-y)*a+(x*y-z)*b+(1-x*x)*c
        t=G*F('1.69')-(a*p+b*q+c*r)
        check=5*p*q*r*r*(1-x*x)-t*(a-b*x)*(b-a*x)*G*G
        print('convexity heights',a,b,c,'degrees',*(verify(poly) for poly in (p,q,r,check)))
if __name__=='__main__':convex(F('1.0295'))
