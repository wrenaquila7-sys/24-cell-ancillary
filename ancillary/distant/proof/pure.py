"""Independent arithmetic for W<=e3, reading the two raw Lean tables."""
from triples import table
from poly24 import P,bigint,basis
from fractions import Fraction as F
from pathlib import Path
from ctypes import CDLL,POINTER,c_int64,c_int
from itertools import product
if not __debug__:raise RuntimeError('requires assertions')
d=16
def coeff():
    poly=P(table())-F('1.79764665e-6')
    A,D=bigint(poly)
    m,l=basis(F('1.514846'),d)
    for j in range(3):
        b={}
        for (i,s,t),a in A.items():
            assert i<=d
            for q in range(d+1):
                k=(s,t,q)
                b[k]=b.get(k,0)+a*m[i,q]
        A=b;D*=l
    return [-((-A.get(k,0)*(1<<45))//D) for k in product(range(d+1),repeat=3)]
def check():
    lib=CDLL(str(Path(__file__).resolve().parent/'pure.so'))
    lib.pure.argtypes=[POINTER(c_int64),c_int]
    lib.pure.restype=c_int
    p=coeff()
    print('Raw W - e3, degree',d,'max bits',max(map(abs,p)).bit_length())
    assert max(map(abs,p))<2**60
    assert lib.pure((c_int64*len(p))(*p),len(p))==1
    print('W <= 1.79764665e-6 verified')
if __name__=='__main__':check()
