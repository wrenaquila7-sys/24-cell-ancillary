"""Rational bounds and provenance for case-checking. No proof-side code imported."""
from pathlib import Path
from fractions import Fraction as F
from functools import cache
from math import isqrt, comb, ceil, floor
from hashlib import sha256
import json

if not __debug__:
    raise RuntimeError("enable checks")
ROOT = Path(__file__).resolve().parents[1]
SCALE = 10**24
def fs(seq):
    return tuple(map(F,seq.split()))
def show(x,places=14):
    # floor
    i = floor(x*10**places)
    a,b = divmod(abs(i),10**places)
    return ('-' if i<0 else '')+f'{a}.{b:0{places}}'
def sq(x):
    x = F(x)
    z = isqrt(x.numerator * SCALE**2 // x.denominator)
    return F(z,SCALE)
def s_up(x):
    return sq(x)+F(1,SCALE)
def cube_up(x):
    assert 0<=x<=1
    if x==0:return F(0)
    a,b=0,SCALE
    while a+1<b:
        n=(a+b)//2
        if n**3*x.denominator >= x.numerator*SCALE**3:b=n
        else:a=n
    return F(b,SCALE)
def atan_lo(x,n=20):
    assert n%2==0 and 0<x<1
    return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(n))
def atan_hi(x):
    return atan_lo(x)+x**41/41
PILO=F(3141592653589793238462643,SCALE)
PIHI=PILO+F(1,SCALE)
assert PILO<16*atan_lo(F(1,5))-4*atan_hi(F(1,239))
assert PIHI>16*atan_hi(F(1,5))-4*atan_lo(F(1,239))
ML,MU=sq(8),s_up(8)
GL,GU=ML-2,MU-2
L6,H6=sq(6),s_up(6)
assert F('2.4494897')<L6<H6<F('2.45')
# Cross-section integral with z=1-d^2/(4 R^2), integrand t^(3/2)/sqrt(1-t).
# Cap = 4*pi/3*R^4*z^(5/2)*sum_j binom(2j,j)/4^j * z^j/(2j+5).
# All coefficients are in (0,1]. Round up the entire sum on a fixed lattice.
_COEFF=[ceil(F(comb(2*j,j)*SCALE,4**j*(2*j+5))) for j in range(66)]
@cache
def C(R,d):
    R,d=F(R),F(d)
    assert R>1 and d>=2
    if d>=2*R:return F(0)
    z=ceil((1-d*d/(4*R*R))*SCALE)
    assert 0<z<=SCALE//2
    v=2*SCALE # remaining series scaled, before multiplying by z^66
    for a in reversed(_COEFF):
        v=a+(v*z+SCALE-1)//SCALE
    w=F(z,SCALE)
    upper=4*PIHI*R**4*w**2*s_up(w)*F(v,SCALE)/3
    return F(ceil(upper*SCALE),SCALE)
def ball(R):
    return F(floor(PILO**2*R**4*SCALE/2),SCALE)
@cache
def base(R,n=24):
    return ball(R)-n*C(R,2)-8
def Wlo(d):
    assert d>=2
    return (max(0,ML-d)/GL)**3
def Whi(d):
    assert d>=2
    return (max(0,MU-d)/GU)**3
def convex(R,d):
    assert 2<=d<ML and 2*R<ML
    assert 3*ML*d-d*d>=8*R**2
def Fhi(R,c,d):
    assert c>0
    return C(R,d)-c*Wlo(d)
def envelope(R,c,d):
    convex(R,d)
    return max(0,Fhi(R,c,d))
def sep(x,y):
    return (x*x+y*y-4)/(2*x*y)
def secant(a,h,e):
    assert 2<=h<ML and 2+a<ML
    assert e>=sep(2+a,h)-h/4

locations={}
for directory in ('wide','pole','prefix','distant/proof','distant/proof/prior'):
    for path in (ROOT/directory).glob('*.json'):
        assert path.stem not in locations
        locations[path.stem]=path
many='e28 d28 b28 c28p'.split()
ordinary='i123 i103 j90'.split()
prefix='w22 w23 w24p u24p'.split()
early='uhigh s410 t450 n393 br418 s450 m370'.split()
cuts=[(line.split()[0],*map(F,line.split()[1:])) for line in (ROOT/'scalar/cuts.txt').read_text().splitlines() if line.strip()]
needed_poles=set(early)|{r[0] for r in cuts}
@cache
def doc(k,ext='json'):
    assert ext in ('json','sph')
    return json.loads(locations[k].with_suffix('.'+ext).read_text(),parse_float=F)
if __name__=='__main__':
    assert len(locations)==62 and len(needed_poles)==21
    for k in locations:
        doc(k)
        if locations[k].parent.name=='pole':
            assert k in needed_poles|set(ordinary+['q66','p90','q73'])
            doc(k,'sph')
    print('PASS 62 volume rows and 27 support files')
