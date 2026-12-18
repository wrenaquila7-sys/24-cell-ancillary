"""Rational bounds for lenses and triples."""
from verify_vol import F, pi, radical
from math import ceil,floor
from itertools import product
from convex import convex

def geom(d,trip=True):
    R,a,hi,lo,mix,tc,cm,e,l0,cut=[F(d[k]) for k in ('R','delta','hi','lo','mix','tc','cm','e','l0','cut')]
    U=R*R; H=1+a/2
    assert 2<=lo<=hi<2*R<=F('2.7') and F('1.2')<R and 0<a<F('.2')
    assert H<R and 2*pi.l/3*(U-1)*radical(U-1)[0]>l0>0
    assert e>=a*(1+(4-hi*hi)/(4+2*a))/(2*hi)
    c=F(1,2)+a/4; q=hi/4+e
    assert c<=q<=F('.65') and q*(hi/2)<1 and q*H<1
    start=2/U-1
    assert 0<cut<start and c*U<1 and 1-3*c*c>0 and 1+start>2*c*H
    # P_hh at height h against a partner at height g.
    def curvature(g,top,inner):
        assert 1/radical(U-1)[1] > top/radical(1-top*top)[0]
        def check(l,x,h,k,depth):
            r1,r2=radical(U-k*k)[0],radical(U-h*h)[1]
            z1,z2=(g-x*k)/radical(1-x*x)[1],(g-x*h)/radical(1-x*x)[1]
            b=pi.h*max(0,r2-z2)*max(0,2*k-l/radical(1-l*l)[1]*(r1+z1))
            if b<=(min(F('1.2'),5*(l-cut)) if inner else cm):return 1
            assert depth<26,(l,x,h,k,b,float(b))
            if x-l>=k-h:
                m=(l+x)/2
                return check(l,m,h,k,depth+1)+check(m,x,h,k,depth+1)
            m=(h+k)/2
            return check(l,x,h,m,depth+1)+check(l,x,m,k,depth+1)
        return check(start,top,F(1),H,0)
    print('lens boxes',curvature(1,c,True),curvature(hi/2,q,False))
    # cross-height upper bound, inner triples
    top=F(0)
    assert (1-c*H)**2*(1-2*c*c/(1+c))>(1-2*c*H/(1+c))**2
    for i in range(floor(1000*start),ceil(1000*c)):
        x,y=F(i,1000),F(i+1,1000)
        r=radical(max(0,U-2/(1+y)))[1]
        ell=(1-2*c*H/(1+x))/radical(1-2*c*c/(1+y))[1]
        assert ell>0
        v=max(0,r-ell)
        b=F(4,3)*radical(2*r*v)[1]*v/radical(1-y*y)[0]*(a/2)**2
        top=max(top,b)
    print('mixed derivative bound',float(top),float(mix))
    # mixed pole triple
    D=U-F('1.5')-(lo*lo-4)/16
    assert 0<D<F('.15')
    box=[(lo/4-2*D,q)]*2+[(F('.5')-2*D,c)]
    g=min(1-x*x-y*y-z*z+2*x*y*z for x,y,z in product(*box))
    t=F(16,105)*(2/lo)/radical(g)[0]
    print('mixed triple g, coefficient, chosen',float(g),float(t),float(tc))
    step=3*c-(9/U-3)/2
    assert 0<step<c
    if trip:convex(H,U,c,step)
    assert mix>=top and tc>=t
if __name__=='__main__':
    from pathlib import Path
    import sys,json
    for file in (sys.argv[1:] or ['uhigh.json','m370.json']):
        geom(json.loads((Path(__file__).resolve().parent/file).read_text()))
