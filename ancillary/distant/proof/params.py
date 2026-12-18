"""Fixed parameters for the proof. All decimal numbers are exact."""
from pathlib import Path
from fractions import Fraction as F
from verify_vol import radical,pi
from math import ceil,floor
import sys,json
root=Path(__file__).resolve().parent
doc=json.loads((root/sys.argv[1]).read_text())
ri,di,m=doc['radius'],doc['limit'],doc['mix']
assert all(type(v)==int for v in (ri,di,m))
assert 1290<=ri<=1340 and 5<=di<=60 and 0<=m<=10000
R,a,mix=F(ri,1000),F(di,1000),F(m,10**7)
K=1<<(29 if doc["degree"][0]>=17 else 32)
U=R**2
ci=500+ceil(F(di,4))
c=F(ci,1000)
width=F(ceil(1000*(3*c-(9/U-3)/2)),1000)
c0=F(floor(10**6*(2*pi.l/3)*(U-1)*radical(U-1)[0]),10**6)
D0=F(floor(1000*(2/U-1)),1000)
assert 0<c-width<c
assert D0<2/U-1 and 13*U<24 and U<2 
print('Radius, limit, C0, D0, mixed, angular simplex',R,a,c0,D0,mix,c,width)
