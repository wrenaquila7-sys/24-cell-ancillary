"""One-sided volume certificate. Standard library with rational arithmetic.
Positive square roots bracketed by integer square roots. Angles from alternating series.
Only single caps and pairs are needed in this module.
"""
from fractions import Fraction as F
from math import isqrt,comb
from functools import lru_cache

S=10**24

def down(x):
    return F((x*S)//1,S)
def up(x):
    return -down(-x)
def radical(x):
    assert x>=0
    a=isqrt((x*S*S)//1)
    return F(a,S),F(a+1,S)

def directed(x,upper=False,places=15):
    v=x*10**places
    n=-((-v)//1) if upper else v//1
    return ('-' if n<0 else '')+str(abs(n)//10**places)+'.'+str(abs(n)%10**places).zfill(places)

class I:
    def __init__(self,x,y=None):
        if isinstance(x,I):self.l,self.h=x.l,x.h
        else:
            assert not isinstance(x,float)
            self.l=F(x);self.h=self.l if y==None else F(y)
        assert self.l<=self.h
    def __neg__(self):return I(-self.h,-self.l)
    def __add__(self,x):
        x=I(x)
        return I(self.l+x.l,self.h+x.h)
    __radd__=__add__
    def __sub__(self,x):return self+-I(x)
    def __rsub__(self,x):return -self+x
    def __mul__(self,x):
        x=I(x)
        v=(self.l*x.l,self.h*x.l,self.l*x.h,self.h*x.h)
        return I(min(v),max(v))
    __rmul__=__mul__
    def __truediv__(self,x):
        x=I(x);assert x.l>0
        return self*I(1/x.h,1/x.l)
    def __rtruediv__(self,x):return I(x)/self
    def __pow__(self,n):
        a=I(1)
        for i in range(n):a=a*self
        return a
    def sqrt(self):
        return I(radical(self.l)[0],radical(self.h)[1])
    def crush(self):
        return I(down(self.l),up(self.h))
    def __repr__(self):
        return '[%s,%s]'%(directed(self.l),directed(self.h,True))

def atan(x):
    x=I(x)
    # 4 atan(x/(sqrt(1+x^2)+1) ... twice)
    for _ in range(2):x=(x/(1+(1+x*x).sqrt())).crush()
    assert 0<=x.l<=x.h<=F(1,4)
    def partial(z,n):return 4*sum((-1)**i*z**(2*i+1)/(2*i+1) for i in range(n))
    return I(down(partial(x.l,22)),up(partial(x.h,23)))

pi=atan(1)*4
R=F(13,10)
b=F(41,40)

def cap(h,u=R**2):
    h=I(h)
    assert 0<h.l<=h.h and h.h**2<u
    s=(u-h*h).sqrt()
    sn=2*h*s/u;cs=2*(h*h/u)-1
    return (4*pi*u**2/3*(3*atan(s/h)/8-sn/4+2*sn*cs/32)).crush()

@lru_cache(None)
def pair(x,h,g,u=R**2):
    assert h>g*x and g>h*x
    if h*h+g*g-2*h*g*x>=u*(1-x*x):return I(0)
    s=I(1-x*x).sqrt()
    def piece(h,g):
        def prim(v):
            return u**2*atan(v)+(h**4-2*u*h*h)*v+(h**4*v**3)/3
        return prim(I(u-h*h).sqrt()/h)-prim((g-h*x)/(h*s))
    return (pi/4*(piece(h,g)+piece(g,h))).crush()

