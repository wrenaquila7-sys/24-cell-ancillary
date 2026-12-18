"""Check one or both 3-point inequalities, no search dependencies."""
import ctypes as ct, sys, math, json, time
from functools import lru_cache
from fractions import Fraction as F
from pathlib import Path
from forms import nets, check, K, ceiling
from geometry import geom
from verify_vol import I, pi, pair, cap, radical
root=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError('need assertions')
L=10000000<<24
N=21
T=ct.c_int64
def arr(x):
    assert all(-(1<<62)<q<1<<62 for q in x)
    return (T*len(x))(*x)
P=ct.POINTER(T)
cb=ct.CFUNCTYPE(T,T,T,T,T)
lib=ct.CDLL(str(root/'cube.so'))
lib.integrate.argtypes=[P,P,ct.c_int]
lib.integrate.restype=T
lib.run.argtypes=[P,ct.c_int,P,P,P,cb,ct.c_int,ct.c_int]
lib.run.restype=ct.c_int
ceil=math.ceil
def weights():
    # f(z)=1/[sqrt(1+z)(1+sqrt(1+z))^2], z=(16/9)(1-t).
    # a[k] are coefficients of t^k. Elementary power series by division.
    def conv(a,b):return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(N+1)]
    def inv(a):
        b=[1/a[0]]
        for i in range(1,N+1):b.append(-sum(a[j]*b[i-j] for j in range(1,i+1))/a[0])
        return b
    a=[F(5,3)]
    for k in range(1,N+1):a.append(a[-1]*F(3-2*k,2*k)*F(-16,25))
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
def cost(x,y,z,b,U):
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
    coeff=[1-9*s*t/16 for t in q]
    assert 0<=min(coeff)<=max(coeff)<=2,(x,y,z,b,coeff)
    moment=lib.integrate(arr([ceil(t*K) for t in coeff]),W,N)
    assert 0<moment<K
    return ceil(F(220,3)*s**3*radical(s/det)[1]*moment/(u*v*w))
def line(x,h,g,U,f):
    if h*h+g*g-2*h*g*x>=U*(1-x*x):return [0,0]
    y=pair(x,h,g,U)
    slope=(pi/4*(U-(h*h+g*g-2*h*g*x)/(1-x*x))**2/I(1-x*x).sqrt())
    factor=K*F(10,23 if f else 3)
    a,b=ceil(factor*(x*slope.h-y.l))+1,ceil(-factor*slope.l)
    assert a>=0 and b<=0
    return [a,b]
def lines(a,U,C,hi,f):
    g=hi/2 if f else F(1)
    end=ceil(4096*C)+1
    assert end<2801 and end*g<4096 and end*(1+a/2)<4096
    return arr([v for h in (F(1),1+a/2) for i in range(2801) for v in (line(F(i,4096),h,g,U,f) if i<=end else [0,0])])
def exact(x):
    assert x.denominator==1
    return int(x)
def run(d,f,limit=9000000,marks=50000):
    a,R,hi,lo,e,cut,cm,tc,lam=[F(d[k]) for k in ('delta','R','hi','lo','e','cut','cm','tc','lam')]
    C=ceiling(d,f);U=R*R
    assert L==10000000<<24 and K==1<<33 and 0<=lam<=1
    print('pole',f,'cube top',C,'heights',1+a/2,hi/2)
    start=time.monotonic()
    @cb
    def tri(i,j,k,h):
        try:
            i,j=sorted((i,j))
            if not h:i,j,k=sorted((i,j,k))
            value=cost(F(i,L),F(j,L),F(k,L),1+a/2 if h else F(1),U)
            assert 0<=value<K
            return value
        except BaseException:
            import traceback,os
            traceback.print_exc()
            os._exit(3)
    buf=[]
    for m,dd,co in nets(d,f):
        assert max(map(abs,co))<2**60
        buf.extend([m,*dd,*co])
    print('Nets',len(buf),'peak bits',max(map(abs,buf)).bit_length(),'time',time.monotonic()-start)
    tab=lines(a,U,C,hi,f)
    D=U-F('1.5')-(lo*lo-4)/16
    charge0=ceil(2*L*D) if f else math.floor(L*(9/U-3)/2)
    par=arr([ceil(K*F(10,3)*lam) if not f else 0,f,exact(C*L),exact(a*L/4),exact(hi*L/4),exact(e*L),exact(lo*L/4),exact(cut*L),
             ceil(K*F(10,3)*a*a/8),ceil(K*F(10,23)*a*a/8*cm),charge0,math.floor(K*F(220,3)*F(d['mix']))])
    def mixed(i):
        t=F(i,100000)
        return ceil(K*10*tc*t**3*radical(t)[1])
    table=arr([mixed(i) for i in range(15001)] if f else [0])
    print('Starting verifier',time.monotonic()-start,flush=True)
    ok=lib.run(arr(buf),len(buf),tab,par,table,tri,limit,marks)
    print('Triple corners',cost.cache_info(),'elapsed',time.monotonic()-start,flush=True)
    assert ok==1
    print('VERIFIED','AAP' if f else 'AAA')
def verify(path,types='01',*opts):
    from hashlib import sha256
    raw=(root/path).read_bytes()
    print("certificate",path,"sha256",sha256(raw).hexdigest())
    d=json.loads(raw)
    check(d);geom(d)
    for f in types:
        assert f in '01'
        run(d,int(f),*map(int,opts))
    if types in ('01','10'):print('ALL ROWS VERIFIED',path)
if __name__=='__main__':verify(*sys.argv[1:])
