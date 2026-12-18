"""Ordered distances, prefix rows and signed charges for the large displacements."""
from base import *
from itertools import combinations_with_replacement, pairwise, product
from collections import Counter

def cap_lo(R,d):
    z=1-d*d/(4*R*R)
    assert 0<z<1
    partial=sum(F(comb(2*i,i),4**i*(2*i+5))*z**i for i in range(35))
    return 4*PILO*R**4*z*z*sq(z)*partial/3

def screen(k,n,upper,tail,exceptions='',minimum='0'):
    row=doc(k)
    R=F(row.get('R','1.26'))
    c=F(row['c'])
    assert row['N']==n and F(row.get('pen',0))==0
    assert 2+F(row['limit'],1000)==F(upper)
    B=base(R,n)+(n-24)*c+F(n*(n-1),20)*F(row['L0'])
    if k=='e28':
        # through d=2.10 use L>=0, no convexity test required at 2
        assert C(R,2)<c and F(row['v0'])>=F('.10')*F(row['v1'])>0
    assert envelope(R,c,F(tail))==0
    bills=[envelope(R,c,t) for t in fs(exceptions)]
    margin=B-sum(bills)
    assert margin>F(minimum),(k,show(margin))
    print(k,'margin',show(margin),'base',show(B),'bill ceilings',*[show(x+F(1,10**14)) for x in bills])
    if k=='h26pp':
        # Negative control, omit d28 restriction, bound from the same scalar chain.
        y=F('2.376')
        assert 28*Whi(y)<24
        # Use the other sides of the enclosures to prove the loss.
        b_hi=PIHI**2*R**4/2-8-n*cap_lo(R,F(2))+(n-24)*c+F(n*(n-1),20)*F(row['L0'])
        debt=cap_lo(R,y)-c*Whi(y)
        assert b_hi<F('.003972') and debt>F('.00346')
        assert F(3,8)+s_up(7)/10<F(16,25)<sep(y,y)
        stress=b_hi-2*debt
        print('   control with two later sites at 2.376, upper bound',show(stress+F(1,10**14)), 'weight <=',show(28*Whi(y)+F(1,10**14)))
        assert stress<0
def screens():
    lows='2 2.10 2.22 2.30'.split()
    for k,l,h in zip(many,lows,lows[1:]+['2.45'],strict=True):
        screen(k,28,h,max(F(l),F('2.10')),minimum='.00256113')
    screen('a27p',27,'2.36','2.36',minimum='.00707627')
    screen('c26p',26,'2.375','2.375','2.36','.00097143')
    screen('h26pp',26,'2.406','2.406','2.375','.00037456')
    screen('h31pp',25,'2.31','2.375',minimum='.00102881')
    screen('h23',23,'2.23','2.375','2.33 2.33','.00136539')
    R,c=fs('1.215 .0048')
    assert envelope(R,c,F('2.375'))==0
    B=ball(R)-8-24*c-sum(envelope(R,c,d) for d in [F(2)]*22+list(fs('2.23 2.33 2.33')))
    assert B>F('.00825965')
    print('cap only d23>=2.23',show(B))

def prefixes():
    R=F('1.26')
    # Upper rational approximation to c_* from the lower sqrt(6) bracket.
    c=C(R,L6)/Wlo(L6)
    assert envelope(R,c,L6)==0
    print('c* upper',show(c+F(1,10**14)))
    for k,n,D,S in [('w22',22,'.23','0'),('w23',23,'.23','0'),('w24p',24,'.23','.16'),('u24p',24,'.16','.123')]:
        d=doc(k)
        assert d['N']==n and d['mode']==2 and F(d['limit'],1000)==F(D)
        slope=F(d['pen'])-3*c/GL
        assert slope>0
        b=base(R,n)+F(n*(n-1),20)*F(d['L0'])+(n-24)*c
        val=b+slope*F(S)-(24-n)*envelope(R,c,F('2.23'))
        print(k,'margin',show(val),'slope',show(slope))
        assert val>F('.000187')
    R=L6/2
    b=ball(R)-8-21*C(R,2)-3*C(R,F('2.23'))
    print('<=21 by 2.23',show(b))
    assert b>F('.11184')

def finish(names,ends,maxpush,z,target):
    delta,z=F(maxpush),F(z)
    ends=fs(ends)
    assert ends[0]==F('2.31') and ends[-1]**2>6
    for k,(l,h) in zip(names.split(),pairwise(ends),strict=True):
        d=doc(k)
        R,c,pen,lam=map(F,(d['R'],d['c'],d['pen'],d['lam']))
        assert d['N']==24 and F(d['limit'],1000)==delta==F(d['delta'])
        assert 2<l<h==F(d['hi']) and d['marginals'][4:]==[-1]*4
        secant(delta,h,F(d['e']))
        assert pen>0 and 0<=lam*delta<=1
        b=base(R)+F(138,5)*F(sum(d['free'][:2]),d['scale'])
        assert envelope(R,c,F('2.406'))==0
        convex(R,l)
        cost=max(Fhi(R,c,l), Fhi(R,c,h))
        if k[0]=='x':
            assert lam==0 and z==F('.1105') and delta==F('.16')
            credit=pen*z
        else:
            assert z==F('.16') and delta==F('.33')
            credit=pen*min(t*(1-lam*t) for t in (z,delta))
        v=b+credit-cost
        print(k,show(l,4),show(h,4),'margin',show(v),'signed debit <=',show(cost+F(1,10**14)))
        assert v>F(target)
        if k=='x45a':
            assert cost<0 and b+credit<0
            print('   control, cost clipped to 0 leaves',show(b+credit))
def ordinal_search():
    # Even ranks for singletons, odd for gaps. Infinity is a separate singleton.
    # sqrt(6) is represented by position only, between 2.406 and 2.45.
    a,b,c,d,e,f,g,h,j,k,m,n,x,inf=range(0,28,2)
    # 2, 2.10, 2.16, 2.22, 2.23, 2.30, 2.31, 2.33,
    # 2.36, 2.375, 2.406, sqrt(6), 2.45, infinity
    hits=Counter()
    rest=Counter()
    for u,v,p,q,r,t in combinations_with_replacement(range(inf+1),6):
        if t<=x:
            # first 28 exist, all later at least the lower endpoint
            if t<=b: hits['e28']+=1
            elif t<=d: hits['d28']+=1
            elif t<=f: hits['b28']+=1
            else:hits['c28p']+=1
        elif r<=j:
            assert t>=j
            hits['a27p']+=1
        elif q<=k:
            assert r>=j and t>=k
            hits['c26p']+=1
        elif q<=m:
            assert r>=k and t>=m
            hits['h26pp']+=1
        elif p<=g:
            assert q>=k
            hits['h31pp']+=1
        elif v>=h:
            assert v>=h and p>=h and q>=k
            if u<=e:
                assert u!=inf
                hits['h23']+=1
            else:hits['cap']+=1
        else:
            assert v<h and v!=inf and p>g and q>m and t>x
            count=24+(p<n)+(q<n)+(r<n)
            assert (count==24)==(p>=n)
            hits['residual']+=1
            rest[count,p==inf]+=1
    assert len(hits)==11 and sum(hits.values())==comb(inf+6,6)
    print('Ordered rank patterns d23..d28',sum(hits.values()),dict(hits))
    print('Remaining patterns by (m, absent p)',dict(rest))
    # m=24 upper join, all comparisons constant within each such rank pattern
    bins=Counter()
    for w,u,v,p in combinations_with_replacement(range(inf+1),4):
        if v>=h or p<n:continue
        if w>e:bins['<=21']+=1
        elif u>e:
            assert w<=e and v>=u>=e
            bins['w22']+=1
        elif v>e:
            assert u<=e and v>=e
            bins['w23']+=1
        elif v>c:
            assert c<=v<=e
            bins['w24p']+=1
        else:
            assert v<=c
            bins['u24p']+=1
    assert len(bins)==5
    print('m24 upper d22..d25 patterns',sum(bins.values()),dict(bins))
    # product of p strips and d24 cases in finish covers since both chains
    # start at 2.31 and extend past sqrt(6) with closed ends.
if __name__=='__main__':
    screens()
    prefixes()
    finish('x33a x35b x38a x41a x45a','2.31 2.33 2.35 2.38 2.41 2.45','.16','.1105','.00037017')
    finish('t32a t34a t36a t40b t45a','2.31 2.3235 2.34 2.3615 2.40 2.45','.33','.16','.00026146')
    ordinal_search()
    print('PASS conditional screen and large-excess joins')
