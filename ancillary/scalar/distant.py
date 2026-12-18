"""Exterior charges, overlaps and the joins using tight16."""
from price import *
from itertools import product

def credit(lo,hi,y,t):
    # Radius 1.30. Actual pole in [lo,hi], maximum mixed cosine r.
    # Argument assumes ANY direction has a contact of cosine at least t.
    R=F('1.30')
    U=R*R
    r=sep(2+y,hi)
    assert F('2.44')<=lo<hi<=F('2.455') and y<=F('.052')
    assert b1<=t<b0 and r<F('.621')<F(2,3)
    if t>r:return None
    # X + Y is at least this much by the second contact argument.
    total=2*t*(r*t+sq((1-r*r)*(1-t*t)))
    if total>r+hi/4:return None
    assert total-r>F('.56')
    b=hi/2
    H=1+y/2
    assert 1<H<b<R and r*b<1 and b*b>(U-1)*(U-b*b)
    def width(u):return sq((U-u*u)*(U-b*b))
    high=(b+width(1))/U
    low_sum=((1+H)*b-width(1)-width(H))/U
    assert high>r
    # The fourth coordinate integrates out with density 2 sqrt(D-h.t).
    A=U-F(3,2)-(lo**2-4)/16
    assert A>0 and contact-2*A>F('.36')
    for x,w,z in product(fs('.56 .621'),fs('.56 .621'),[F('.36'),c]):
        assert 1-x*x-w*w-z*z+2*x*w*z>F('.33')
    T=F(32,105)*A**3*s_up(A)/(lo*sq(F('.33')))
    P=PILO*U**2*(high-r)**2*max(0,total-low_sum)**3/(48*(1-r*r)**2*s_up(1-r*r))
    return max(0,P-T)
def cover():
    check_edges()
    rot_check()
    exclude()
    # Cover using conditional (P) and (Q). Tight16 includes +.0195 E.
    used=set()
    end=F('.018')
    for line in [
        '.018 .021 1 l17 rt08 rtlow row32',
        '.021 .022 1 l17 rt08 row20 row32',
        '.022 .023 1 rinner rt08 row20 row32',
        '.023 .026 1 rinner row20 row32',
        '.026 .031 1 rinner rowmid rowhigh',
        '.031 .036 .885 tight16 bm rowhigh',
        '.036 .039 .899 tight16 bm bh',
        '.039 .041 .909 tight16 bh',
        '.041 .043 .918 tight16 bh']:
        x,y,r,keys=line.split(maxsplit=3)
        assert F(x)==end<F(y)
        end=F(y)
        goal='.00004976' if end<=F('.031') else '.00013494'
        used|=sweep(x,y,r,keys,rot=F(x)>=F('.031'),goal=goal)
    assert end==F('.043')
    T,y,k=fs('.604 .050 .953')
    assert slope(y,k)>0
    threshold=b0-gap*s_up(allowance(y,k))
    assert threshold>T
    z=credit(F('2.45'),F('2.455'),y,T)
    assert z>F('.00019772')
    print('common contact threshold >',show(threshold),'two-lens credit >',show(z))
    for l,h,r,keys,step in [('.043','.049','.948','tight16 bx2','.0005'),
                             ('.049','.050','.953','tight16','.001')]:
        used|=sweep(l,h,r,keys,True,'2.45',F('.00019'),step)
        used|=sweep(l,h,r,keys,True,'2.455',F(0),step)
    sweep('.050','.059','1','tight16',False,'2.45',F(0),'.0045')
    assert used=={k for k,p in locations.items() if p.relative_to(ROOT).parts[0]=='distant'}
    print('PASS distant strips, 12 rows')
if __name__=='__main__':cover()
