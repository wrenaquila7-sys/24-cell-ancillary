#!/usr/bin/env python3
"""Polynomial helpers for the integer Bernstein subdivision.
No solver output read except the JSON certificate. Run with assertions enabled.
"""
from fractions import Fraction as Rat
from itertools import combinations_with_replacement
from math import prod,comb,lcm
from pathlib import Path
from functools import lru_cache
import time,sys,json,subprocess
ROOT=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError('need asserts')
# sparse polynomials in X,Y,Z, total degree <= 20 in the supplied certificates
class P(dict):
    def __init__(self,k=0):
        if isinstance(k,dict):super().__init__(k)
        else:super().__init__({(0,0,0):Rat(k)} if k else {})
    def __add__(self,b):
        if not isinstance(b,P):b=P(b)
        c=P(self)
        for i,v in b.items():
            z=c.get(i,0)+v
            if z:c[i]=z
            elif i in c:del c[i]
        return c
    __radd__=__add__
    def __neg__(self):return P({k:-v for k,v in self.items()})
    def __sub__(self,b):return self+-b
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        if not isinstance(b,P): return P({k:v*b for k,v in self.items()}) if b else P()
        c={}
        for (i,j,k),v in self.items():
            for (p,q,r),w in b.items():
                h=(i+p,j+q,k+r)
                c[h]=c.get(h,0)+v*w
        return P({h:v for h,v in c.items() if v})
    __rmul__=__mul__
    def __truediv__(self,n):return self*Rat(1,n)
    def __pow__(self,n):
        assert n>=0
        if n==0:return P(1)
        if n==1:return self
        h=self**(n//2)
        return h*h*self if n%2 else h*h
X,Y,Z=[P({a:Rat(1)}) for a in [(1,0,0),(0,1,0),(0,0,1)]]
G=1-X**2-Y**2-Z**2+2*X*Y*Z
def permute(P0,inds):
    # replace (X,Y,Z) by (t[inds[0]],t[inds[1]],t[inds[2]])
    inv=[inds.index(j) for j in range(3)]
    return P({tuple(t[i] for i in inv):v for t,v in P0.items()})
def verify_pd(M):
    n=len(M)
    assert n and all(len(row)==n for row in M)
    assert all(isinstance(M[i][j],int) and M[i][j]==M[j][i] for i in range(n) for j in range(n))
    # Exact symmetric elimination with positive pivots
    A=[list(map(Rat,r)) for r in M]
    while A:
        assert A[0][0]>0
        A=[[A[i][j]-A[i][0]*A[0][j]/A[0][0] for j in range(1,len(A))] for i in range(1,len(A))]
def dot(u,M,v):
    assert len(u)==len(M)==len(v)
    return sum((a*sum((b*w for b,w in zip(row,v) if w),P()) for a,row in zip(u,M) if a),P())
def bigint(A):
    den=lcm(*(v.denominator for v in A.values()))
    return {k:v.numerator*(den//v.denominator) for k,v in A.items()},den
@lru_cache(None)
def basis(L,n):
    # coefficient at Bernstein index r of (-1+L*x)^p, expanded to degree n
    S={(p,r):sum(comb(p,q)*(-1)**(p-q)*L**q*Rat(comb(r,q),comb(n,q))
                 for q in range(min(p,r)+1)) for p in range(n+1) for r in range(n+1)}
    return bigint(S)
