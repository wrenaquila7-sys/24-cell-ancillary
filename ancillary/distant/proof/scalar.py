"""Rational geometric comparisons. Li's marked angular inequality is an input."""
from verify_vol import I, F, radical, pi, cap
if not __debug__:raise RuntimeError('require assertions')
from params import a,c,U,D0,ci,width,c0,mix
def curvature():
    # For 1<=h<=1+a/2. Bound P_hh by clamping 5(x-D0) to [0,1.35].
    # Factor pi*(r-z)*(2*h-b*(r+z)) for r>=z.  r=sqrt(U-h^2), z=(1-x*h)/sqrt(1-x^2).
    # r-z decreases with h, increases with x. r+z decreases with both, b increases with x.
    assert 1/I(U-1).sqrt().h > c/I(1-c**2).sqrt().l
    assert ((2/U-1+D0)/2) < 2/U-1
    def rad(h):return radical(U-h*h)
    def bound(l,x,h,k):
        r1,r2=rad(k)[0],rad(h)[1]
        s2=radical(1-l*l)[1]
        # z1,z2 require a lower bound, so use the upper radical at x
        z1=(1-x*k)/radical(1-x*x)[1]
        z2=(1-x*h)/radical(1-x*x)[1]
        return pi.h*max(0,r2-z2)*max(0,2*k-l/s2*(r1+z1))
    def check(l,x,h,k,depth):
        if bound(l,x,h,k)<=min(F('1.35'),F(5)*(l-D0)):return 1
        assert depth<26,(l,x,h,k)
        if x-l>=k-h:
            m=(l+x)/2
            return check(l,m,h,k,depth+1)+check(m,x,h,k,depth+1)
        m=(h+k)/2
        return check(l,x,h,m,depth+1)+check(l,x,m,k,depth+1)
    print('Lens curvature boxes',check(((2/U-1+D0)/2),c,F(1),1+a/2,0))
    assert 2*pi.l/3*(U-1)*radical(U-1)[0]>c0
def cross():
    # Bound T_{h_i h_j} by mix/(a/2)^2 on the active part.
    H=1+a/2
    assert (9/U-3)/2>3*c-width
    assert 1-3*c*c>0 and c*U<1
    assert 1+((2/U-1+D0)/2)>2*c*H
    assert 1-c*H>(1-2*c*H/(1+c))/radical(1-2*c*c/(1+c))[0]
    top=F(0)
    for i in range(int(D0*1000),ci):
        x,y=F(i,1000),F(i+1,1000)
        r=radical(max(0,U-2/(1+y)))[1]
        ell=(1-2*c*H/(1+x))/radical(1-2*c*c/(1+y))[1]
        assert ell>0
        v=max(0,r-ell)
        b=F(4,3)*radical(2*r*v)[1]*v/radical(1-y*y)[0]*(a/2)**2
        top=max(top,b)
    print('Mixed triple penalty up to',float(top))
    assert top<mix
if __name__=='__main__':
    curvature();cross()
    from convex import convex
    convex(1+a/2)
