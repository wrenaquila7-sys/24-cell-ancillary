"""Check the two tables and the error in (Q) using the pinned source files as data."""
from pathlib import Path
from fractions import Fraction as Q
from math import comb
from itertools import permutations,product
from collections import defaultdict
import re,sys
if not __debug__:raise RuntimeError('use assertions')
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root/'distant/proof'))
from triples import read,table
def src(name):return (root/('distant/li/'+name+'.lean')).read_text()
def val(s,t):return Q(re.search(r'def '+t+' : ℝ := (.*)',src(s))[1])
M=Q('7.34847')
eta,zeta,e3,eA,eB=[val('CountEdgeII',t) for t in ['η','ζ','e₃','eA','eB']]
fee=val('CountCosts','feeII')
assert 54<M*M and e3==Q(35952933,20000000000000) and fee<Q('3.82118e-11')
X=92*e3+10626*fee+276*M*(eta+eA)+12*(M*M-1)*(zeta+eB)
assert eta+eA>=0 and zeta+eB>=0 and X<Q('.000358518')
assert Q('.000358517814388') < X < Q('.000358517814389')
print('fee',float(fee),'error',float(X), '(rounded)')
def unpack(s):
    b=src(s)
    k,a,limbs,d=re.search(r': Tab := ⟨(\d+),(\d+),creditNat% "([0-9:]+)",(\d+)⟩',b).groups()
    k,a,d=int(k),int(a),int(d)+1
    n=int(''.join(int(v).to_bytes(64,'big').hex() for v in limbs.split(':')),16)
    assert n.bit_length()<=(a+1)*comb(k+3,3)
    out={}
    for x,y,z in product(range(k+1),repeat=3):
        if x+y+z>k:continue
        rank=comb(k+3,3)-comb(k-z+3,3)+y*(k-z+1)-comb(y,2)+x
        v=((n>>(rank*(a+1)))&((2<<a)-1))-(1<<a)
        if v:out[(x,y,z)]=Q(v,d)
    assert out==dict(read(s+'.lean'))
    print(s,'degree',k,'nonzero coefficients',len(out))
    return out
line=unpack('CountPurePieceII');face=unpack('CountPureFaceII')
data=re.search('def faceIIRaw .*?305 "(.*?)",2\\^192',src('CountColumns'))[1].split()
assert len(data)==305
def affine(i):
    return [comb(i,j)*Q(1000000,757423)**j*Q(242577,757423)**(i-j) for j in range(i+1)]
p=defaultdict(Q)
for v in data:
    k,t=map(int,v.split(','))
    assert (k&32767)==0
    u,a,b=(affine(k>>h&31) for h in (25,20,15))
    for (x,m),(y,n),(z,l) in product(enumerate(u),enumerate(a),enumerate(b)):
        p[x,y,z]+=Q(t,1<<192)*m*n*l
assert face=={i:v for i,v in p.items() if v}
print('exact match to 305-term faceII after change₃')
W=table()
for x,y,z in product(range(17),repeat=3):
    L=sum(line.get(k,0) for k in [(x,y,z),(y,z,x),(z,x,y)])
    assert W.get((x,y,z),0)==L+77*sum(face.get(k,0) for k in permutations((x,y,z)))
print('combined W checked',len(W))
