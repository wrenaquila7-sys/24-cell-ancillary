"""Cover tests. 4 labels the top (unbounded p, including absence).
All finite p thresholds are smaller. All S thresholds are below 1.
"""
from base import *
from itertools import product, pairwise
TOP=F(4)
def atoms(vals):
    ends=sorted(set(vals))
    return sorted(set(ends)|{(l+h)/2 for l,h in pairwise(ends)})
def check_rectangles(tag,domain,rects,omit=None):
    # Rectangles are k, lower p, upper p, lower S, upper S.
    a,b,c,d=domain
    assert a<b and c<d and b<=TOP
    pp={a,b}
    ss={c,d}
    for k,l,h,u,v in rects:
        assert l<h and u<v
        pp.update(z for z in (l,h) if a<=z<=b)
        ss.update(z for z in (u,v) if c<=z<=d)
    if omit is not None:rects=[r for r in rects if r[0]!=omit]
    total=0
    for p in atoms(pp):
        active=[(u,v) for k,l,h,u,v in rects if l<=p<=h]
        for S in atoms(ss):
            total+=1
            if not any(u<=S<=v for u,v in active):
                if omit is None:raise AssertionError((tag,p,S))
                print('   control without',omit,'uncovered p,S',show(p,8),show(S,8))
                return
    assert omit is None
    print('PASS',tag,'rectangles',len(rects),'endpoint and gap products',total)
