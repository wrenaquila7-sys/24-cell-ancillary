"""Exact Li edge sign checks, scalar joins and single-direction exclusions."""
from univariate import *
from rectangles import *
from poles import bands
from collections import Counter
import re
c,b0,b1,v0,e0,eps=fs('.514846 .70741 .59407 .155143 .13559 .000359')
gap=b0-b1
turn=F('.55')
contact=F(1,2)
def lean(name):
    f=ROOT/'distant/li'/(name+'.lean')
    data=f.read_bytes()
    return data.decode()
def prices(name):
    pairs=re.findall(r'\(([-0-9/]+):ℝ\)\s*\*\s*T (\d+) \(unit 0.514846 [xt]\)',lean(name))
    assert [int(k) for w,k in pairs]==list(range(17))
    return tuple(F(w) for w,k in pairs)
Rcoef=prices('CountEdgeII')
Ycoef=prices('PriceII')
Dcoef=minus(Rcoef,Ycoef)
def normalized(l,h):
    return (2*(l+1)/(1+c)-1,2*(h-l)/(1+c))
@cache
def slope(y,k):
    assert 0<y<=F('.059') and 0<k<=1
    h=contact+y/4
    assert h<=c and F(9,4)*y<e0
    p=plus(series(Dcoef,normalized(contact,h)),(-(e0+eps)/276,k*(h-contact)))
    return positive(p)
def check_edges():
    # E<=9S/4: neighbours above .5 project to S^2 with upper cosine t.
    t=(4*c-1)/3
    g=prod(prod((-t,1),(1,1)),prod((F(3,5),1),(F(3,5),1)))
    L=[(F(1),),(F(0),F(1))]
    for n in range(2,5):
        L.append(times(F(1,n),minus(prod((0,2*n-1),L[-1]),times(n-1,L[-2]))))
    residual=g
    lc=[]
    for j in reversed(range(5)):
        x=residual[j]/L[j][j]
        lc.append(x)
        residual=minus(residual,times(x,L[j]))
    assert not any(residual) and min(lc)>0 and sum(lc)<10*lc[-1]
    assert positive(plus(series(Dcoef,normalized(F(-1),contact)),(-(e0+eps)/276,)))
    terms=re.findall(r'\(([-0-9/]+):ℝ\)\s*\*\s*zonal (\d+) x',lean('PriceII'))
    assert [int(j) for w,j in terms]==[1,2,3,4,5,11,15,21]
    theta=[F(0)]*21
    for w,j in terms:theta[int(j)-1]=F(w)
    assert min(theta)>=0
    Z=zonal(theta,(-1,1+c))
    assert Z[0]==sum(t*((-1)**j+F(1,23)) for j,t in enumerate(theta,1))
    assert positive(minus(plus(series(Ycoef,normalized(F(-1),c)),(v0/276,)),Z))
    assert slope(F('.059'),F(1))
    print('PASS price signs, Delsarte neighbour bound',show(sum(lc)/lc[-1]))
def price(m,d):
    k=sep(m,d)
    assert b1<k<b0
    return ((b0-k)/gap)**2
def allowance(y,k):
    return 1-(e0-k*9*y/4)/v0
def rot_check():
    d,Y,rmax=fs('2.66 .05 .68')
    assert sep(2+Y,d)<rmax and d*d<8
    g=Y/(2*F('2.4'))
    A=d*d-4
    lo=turn*(1-A/4)/(1-A/(4+2*Y))
    assert (2*lo)**2>1+2*rmax*g/(1-rmax*rmax)
    mutual=1-2/d**2+2*g/sq(1-rmax**2)
    assert mutual<F(3,4)
    print('PASS simultaneous auxiliary rotation, post-move cosine <',show(mutual+F(1,10**14)))
def exclude():
    end=F('.043')
    for l,y,k,p in bands():
        assert l==end<y and slope(y,k)>0
        end=y
        s=p/4
        b=sep(2+turn*y,p)
        r=sep(2+y,p)
        assert 2<p<ML and 0<s<b<r<b0
        assert 2*(b-s)>=r-s
        assert 4*(b-s)**2*(1-r*r)>(r-s)**2*(1-s*s)
        N=allowance(y,k)
        assert 0<N<min(1,((b0-b)/gap)**2)
        print('one test direction: S <=',show(y,4),'excludes p <=',show(p,6),'excess over permitted price',show(min(1,((b0-b)/gap)**2)-N))
    assert end==F('.059')
@cache
def payment(R,m,n):
    if n<=price(m,2*R):return F(0)
    assert n<1
    b=b0-gap*s_up(n)
    assert b>0 and m*m*b*b>m*m-4
    d=m*b+sq(m*m*b*b-m*m+4)
    assert 2<=d<=2*R
    return C(R,d)
@cache
def row(k):
    d=doc(k)
    tight=k=='tight16'
    R=F(d.get('radius',1300),1000)
    a=F(d.get('limit',59),1000)
    q,t,lam=map(F,(d.get('price',0),d.get('n',0),d['lam']))
    assert q>=0 and 0<=t<=1 and d['m1']<=0
    assert d.get('bonus',0) in [0,1] and d['scale']>0
    if tight:
        assert (q,lam,R,a)==fs('0 .0195 1.30 .059')
    else:
        assert lam==0 and d['radius'] and d['limit']
    assert a<=F('.059') and 2*R<=F('2.66')
    return R,a,q,t,lam
@cache
def value(k,x):
    R,a,q,t,lam=row(k)
    s=x/a
    assert 0<=s<=1
    d=doc(k)
    w=d['L']+d['V']*s/8+(s-1)*(d['m0']+d['m1']*s/12)/22
    return base(R)+F(138,5)*w/d['scale']

def interval(x,y,keys,k,rot,p,credit,goal):
    assert x<y and slope(y,k)
    m=2+(turn if rot else F(1))*y
    assert y<=F('.05') or not rot
    rr=max(row(key)[0] for key in keys)
    assert F('2.4')<2*rr<=F('2.66') and 54*price(m,2*rr)>1
    assert 0<1-2/(2*rr)**2<F(3,4)
    N=allowance(y,k)
    pole=p if p else F('2.4')
    u=price(m,pole)
    assert 0<N<1 and (p or N<u) and 0<u<1
    assert pole<2*min(row(key)[0] for key in keys)
    const=e0-9*k*y/4
    assert const>0
    hinge=1-e0/v0
    # Test a single constant bound on -Y on either side of the fitted price.
    # Split at each change of the count of full individual debits.
    def lower(key,l,h):
        R,a,q,t,lam=row(key)
        assert credit==0 or R==F('1.30')
        assert y<=a
        A=min(value(key,x),value(key,y))
        def endpoint(n):
            j,rem=divmod(n,u)
            cost=j*C(R,pole)+payment(R,m,rem)
            mismatch=q*(n-t)*(v0 if n<=t else const/(1-l))
            excess=lam*max(F(0),e0-v0*(1-n))/k
            return A-eps*q+mismatch+excess-cost+credit
        return min(endpoint(w) for w in (l,h,t,hinge) if l<=w<=h)
    def split(l,h,depth=0):
        val,key=max((lower(key,l,h),key) for key in keys)
        if val>goal:return [(l,h,key,val)]
        if depth>=16:raise AssertionError(('open',str(x),str(y),str(p),show(l),show(h),key,show(val)))
        mid=(l+h)/2
        return split(l,mid,depth+1)+split(mid,h,depth+1)
    ends=sorted({F(0),N}|{i*u for i in range(1,floor(N/u)+1)})
    parts=[]
    for l,h in pairwise(ends):parts.extend(split(l,h))
    assert parts[0][0]==0 and parts[-1][1]==N
    assert all(a[1]==b[0] for a,b in pairwise(parts))
    return parts
def sweep(l,h,k,names,rot=False,p='0',credit=F(0),step='0.0005',goal='.000030'):
    l,h,k,p,step,goal=map(F,(l,h,k,p,step,goal))
    used=Counter()
    margin=F(1)
    assert (h-l)%step==0
    for j in range((h-l)//step):
        x=l+j*step
        parts=interval(x,x+step,names.split(),k,rot,p,credit,goal)
        result=min(z for _,_,_,z in parts)
        margin=min(margin,result)
        used.update(key for _,_,key,_ in parts)
    print('sweep',show(l,4),show(h,4),'p>=',show(p,6),'margin',show(margin),'pieces',dict(used))
    return set(used)
if __name__=='__main__':
    check_edges()
    rot_check()
    exclude()
