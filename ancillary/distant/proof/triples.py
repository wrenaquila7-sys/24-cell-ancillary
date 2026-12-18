"""Li v2 pure triple expression before the SOS majorant."""
from pathlib import Path
from fractions import Fraction as F
from itertools import permutations
from functools import lru_cache
from collections import defaultdict
import re
root=Path(__file__).resolve().parents[1]
def read(file):
    from hashlib import sha256
    p=root/'li'/file
    assert sha256(p.read_bytes()).hexdigest()=={
        'CountPureFaceII.lean':'218992b4f8fde38ab1a13e55e434f5994122ccc153f3367ae282a635b14e8fbe',
        'CountPurePieceII.lean':'ba0f68564891ad45ca10a53e7c59e2de2ba0ea045a92568a0fceac74a6429dfe'}[file]
    s=p.read_text()
    h=re.findall(r': Tab := ⟨([0-9]+),([0-9]+),creditNat% "([0-9:]+)",([0-9]+)⟩',s)
    assert len(h)==1
    k,a,n,d=h[0]; k,a,d=int(k),int(a),int(d)+1
    v=0
    for limb in n.split(':'):
        assert 0<=int(limb)<2**512
        v=(v<<512)+int(limb)
    for z in range(k+1):
        for y in range(k+1-z):
            for x in range(k+1-z-y):
                u=v%(1<<(a+1))-(1<<a)
                v>>=a+1
                if u:yield (x,y,z),F(u,d)
    assert v==0
@lru_cache(None)
def table():
    D=defaultdict(F)
    for ix,v in read('CountPurePieceII.lean'):
        for i in range(3):
            D[ix[i:]+ix[:i]]+=v
    for ix,v in read('CountPureFaceII.lean'):
        for j in permutations(ix):
            D[j]+=77*v
    assert all(D[ix]==D[j] for ix in D for j in permutations(ix))
    return {k:v for k,v in D.items() if v}
