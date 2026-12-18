"""Polynomials on t in [0,1], represented by ascending power lists."""
from base import *
from itertools import zip_longest
from math import lcm

def plus(*args):
    return tuple(sum(v) for v in zip_longest(*args,fillvalue=F(0)))
def times(n,p):
    return tuple(n*a for a in p)
def minus(p,q):
    return plus(p,times(-1,q))
def prod(p,q):
    c=[F(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):c[i+j]+=a*b
    return tuple(c)
@cache
def cheb(x,m,second=False):
    p=[(F(1),),times(2 if second else 1,x)]
    for _ in range(2,m+1):
        p.append(minus(prod(times(2,x),p[-1]),p[-2]))
    return p[:m+1]
def series(coeffs,x,den=1):
    if not coeffs:return (F(0),)
    return plus(*(times(F(a,den),T) for a,T in zip(coeffs,cheb(x,len(coeffs)-1),strict=True)))
def zonal(coeffs,x):
    # indexing starts at 1
    U=cheb(x,len(coeffs),True)
    return plus((F(0),),*(times(v,plus(times(F(1,j+1),U[j]),(F(1,23),))) for j,v in enumerate(coeffs,1) if v))
def bern(p):
    n=len(p)-1
    v=[F(a,comb(n,i)) for i,a in enumerate(p)]
    return [sum(comb(i,k)*v[k] for k in range(i+1)) for i in range(n+1)]
def bisect(u):
    a,b=[],[]
    n=len(u)-1
    while u:
        a.append(u[0]<<n)
        b.append(u[-1]<<n)
        n-=1
        u=[v+w for v,w in zip(u,u[1:])]
    return a,b[::-1]
def upper(p,depth=13):
    # Exact dyadic de Casteljau. Prune if convex hull gives an endpoint maximum.
    B=bern(p)
    den=lcm(*(v.denominator for v in B))
    u=[int(v*den) for v in B]
    deg=len(u)-1
    def visit(u,d):
        m=max(u)
        if not d or m==max(u[0],u[-1]):return m<<(d*deg)
        return max(visit(v,d-1) for v in bisect(u))
    v=F(visit(u,depth),den<<(depth*deg))
    return F(ceil(v*SCALE),SCALE)
def positive(p):
    B=bern(p)
    den=lcm(*(v.denominator for v in B))
    def visit(u,d):
        if min(u)>0:return 1
        assert d and min(u[0],u[-1])>0
        return sum(visit(v,d-1) for v in bisect(u))
    return visit([int(v*den) for v in B],40)
