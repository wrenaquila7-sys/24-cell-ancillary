"""Exact pair intervals and bounds for triples. See Sections 12 to 15 of the paper.
"""
import ctypes as ct, sys, math, json, time
from functools import lru_cache
from fractions import Fraction as F
from pathlib import Path
from forms import nets, c, a
import os
root=Path(__file__).resolve().parent
from verify_vol import I, pi, pair, cap, radical
if not __debug__:raise RuntimeError('need assertions')
from params import K
L=4000<<24
N=25
from params import U,di,ri,D0,doc
T=ct.c_int64
def arr(x):return (T*len(x))(*x)
P=ct.POINTER(T)
cb=ct.CFUNCTYPE(T,T,T,T,T)
lib=ct.CDLL(str(root/os.getenv('CUBE_LIB','cube.so')))
lib.scale.argtypes=[T]
lib.scale.restype=None
lib.scale(K)
lib.integrate.argtypes=[P,P,ct.c_int]
lib.integrate.restype=T
lib.run.argtypes=[P,ct.c_int,P,T,cb,ct.c_int,ct.c_int,ct.c_int,ct.c_int,ct.c_int]
lib.run.restype=ct.c_int
ceil=math.ceil
def weights():
    # f(z)=1/[sqrt(1+z)(1+sqrt(1+z))^2], z=(33/16)(1-t).
    # a[k] are coefficients of t^k. Elementary power series by division.
    def conv(a,b):return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(N+1)]
    def inv(a):
        b=[1/a[0]]
        for i in range(1,N+1):b.append(-sum(a[j]*b[i-j] for j in range(1,i+1))/a[0])
        return b
    a=[F(7,4)]
    for k in range(1,N+1):a.append(a[-1]*F(3-2*k,2*k)*F(-33,49))
    b=inv([a[0]+1]+a[1:])
    f=conv(inv(a),conv(b,b))
    rem=F(1,4)-sum(f)
    assert min(f)>0 and 0<rem<F(1,20000)
    print('uniform series tail',float(rem))
    f[0]+=rem
    # Includes the factor 1/2 for the triangle area.
    # integrate r^(k+2) (1-r)^(i-k+1/2) against dr.
    def beta(k,i):
        return math.factorial(k+2)*F(2**(k+3),math.prod(range(2*(i-k)+3,2*i+8,2)))
    assert beta(0,0)==F(16,105)
    vals=[sum(f[i]*math.comb(i,k)*beta(k,i)/2 for i in range(k,N+1)) for k in range(N+1)]
    return arr([ceil(K*v) for v in vals])
W=weights()
@lru_cache(None)
def cost(x,y,z,b):
    if U*(3+2*(x+y+z))<=(b+2)**2:return 0
    det=1-x*x-y*y-z*z+2*x*y*z
    assert det>0
    a,c,d=(1-z*z)/det,(1-y*y)/det,(1-x*x)/det
    e,f,g=(y*z-x)/det,(x*z-y)/det,(x*y-z)/det
    u,v,w=a*b+e+f,e*b+c+g,f*b+g+d
    assert min(u,v,w)>0
    s=U-(u*b+v+w)
    if s<=0:return 0
    q=[a/u**2,c/v**2,d/w**2,e/u/v,f/u/w,g/v/w]
    coeff=[1-16*s*t/33 for t in q]
    assert 0<=min(coeff)<=max(coeff)<=2,(x,y,z,b,coeff)
    moment=lib.integrate(arr([ceil(t*K) for t in coeff]),W,N)
    assert 0<moment<K
    return ceil(F(220,3)*s**3*radical(s/det)[1]*moment/(u*v*w))
def line(x,h,g):
    if h*h+g*g-2*h*g*x>=U*(1-x*x):return [0,0]
    y=pair(x,h,g,U)
    slope=(pi/4*(U-(h*h+g*g-2*h*g*x)/(1-x*x))**2/I(1-x*x).sqrt())
    factor=K*F(10,3)
    a,b=ceil(factor*(x*slope.h-y.l))+1,ceil(-factor*slope.l)
    assert a>=0 and b<=0
    return [a,b]

def lines():
    return arr([v for h in (F(1),1+a/2) for i in range(2305) for v in line(F(i,4096),h,F(1))])
@cb
def tri(i,j,k,h):
    try:
        i,j=sorted((i,j))
        if not h:i,j,k=sorted((i,j,k))
        value=cost(F(i,L),F(j,L),F(k,L),1+a/2 if h else F(1))
        assert 0<=value<K
        return value
    except BaseException:
        import traceback,os
        traceback.print_exc()
        os._exit(3)
def verify(doc,limit=3000000,marks=20000):
    start=time.monotonic()
    assert a==F(di,1000) and c==F(2000+di,4000) and L==4000<<24 and K in (1<<29,1<<32)
    lam=F(doc['lam'])
    assert 0<=lam<=1 and doc==__import__("params").doc
    from convex import convex
    from scalar import curvature,cross
    curvature();cross()
    convex(1+a/2)
    buf=[]
    for m,dd,co in nets(doc):
        assert max(map(abs,co))<2**60
        buf.extend([m,*dd,*co])
    print('Nets',len(buf),'peak bits',max(map(abs,buf)).bit_length(),'time',time.monotonic()-start)
    tab=lines()
    print('Starting verifier',time.monotonic()-start,flush=True)
    ok=lib.run(arr(buf),len(buf),tab,ceil(F(10,3)*lam*K),tri,limit,marks,di,ri,int(D0*1000))
    print('Triple corners',cost.cache_info(),'elapsed',time.monotonic()-start,flush=True)
    assert ok==1
    print('ALL ROWS VERIFIED')
if __name__=='__main__':
    verify(json.loads((root/sys.argv[1]).read_text()),*map(int,sys.argv[2:]))
