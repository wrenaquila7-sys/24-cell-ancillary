"""Single-pole bounds, the closer-pole rectangles and the two Table 2 exclusions."""
from univariate import *
from rectangles import *
from itertools import pairwise
from collections import Counter
def parameters(k):
    d=doc(k)
    return F(d['delta']), TOP if d.get('inner',False) else F(d['hi'])
@cache
def gross(k):
    d=doc(k)
    a,hi=parameters(k)
    inner=(k in ordinary)
    assert (hi==TOP)==inner and F(d['lam'])>=0
    h,e,R=map(F,(d['hi'],d['e'],d['R']))
    if not inner:
        assert 2<=F(d['lo'])<=h<2*R
        secant(a,h,e)
    m=d['marginals']
    assert len(m)==8 and min(m)>=0
    vals=d['free']
    i=2
    pol=[]
    for j,degree in enumerate(m):
        n=degree+1-int(j<2)
        block=vals[i:i+n]
        if inner and (j<4 or j>=6):assert all(u==0 for u in block)
        if j>=4:
            c=F(1,2)+a/4 if j<6 else h/4+e
            b=F(d['s' if j<6 else 'sp'])
            pol.append(series(block,(-1,2*(1+c)/(1+b)),d['scale']))
        i+=n
    assert i==len(vals)
    if inner:assert vals[1]==0
    # The same zonal combination at both endpoints in the pair mark.
    coeff=doc(k,'sph')[0]
    assert all(type(u)==int and u>=0 for u in coeff)
    add=zonal([F(u,10**10) for u in coeff],(-1,F(3,2)+a/4))
    A=upper(plus(pol[0],add))
    B=upper(plus(pol[0],pol[1],add))
    C0=upper(pol[2])
    C1=upper(plus(pol[2],pol[3]))
    if inner:assert C0==C1==0
    v=A/22+2*C0/23
    z=(B-A)/264+(C1-C0)/276
    # Use a lower tangent for z>0.
    b=base(R)+F(138,5)*F(vals[0]+vals[1],d['scale'])
    def cost(S):
        s=S/a
        assert 0<=s<=1
        return b+F(138,5)*(s-1)*(v+z*(s if z<0 else 1))
    print('Support',k,'ordinary-only' if inner else 'with pole','a,h,R',show(a,5),show(hi,5),show(R,4),'v,z',show(v),show(z))
    return cost,R

@cache
def cap_of_weight(R,w):
    assert 0<=w<1
    if not w:return F(0)
    d=ML-GL*cube_up(w)
    convex(R,d)
    return C(R,d)

def margin(k,l,h,u,v,q=F(2),tight=False,endpoint_only=False):
    a,H=parameters(k)
    assert F(0)<=u<v<=a and 2<l<h<=H
    A,R=gross(k)
    first=Whi(l)
    nxt=Whi(max(q,l))
    assert 0<nxt<=first<1
    convex(R,ML-GL*cube_up(first))
    G=3/GL
    # Jensen's inequality, tangent to the enlarged allowance at S0.
    S0=(u+v)/2 if tight else F(0)
    r=1-S0/(24*GL)
    slope=G*r*r
    intercept=24*(1-r**3)-S0*slope
    assert min(slope,intercept)>=0
    def net(S):
        w=slope*S+intercept
        if w<=first:return A(S)-cap_of_weight(R,w)
        j,b=divmod(w-first,nxt)
        assert 0<=b<nxt
        return A(S)-cap_of_weight(R,first)-j*cap_of_weight(R,nxt)-cap_of_weight(R,b)
    pts=[u,v]
    if not endpoint_only:
        count=floor((slope*v+intercept-first)/nxt)
        for j in range(count+1):
            S=(first+j*nxt-intercept)/slope
            if u<S<v:pts.append(S)
    return min((net(S),S) for S in pts),len(pts)-2

def early_cover(bands):
    rects=[]
    for u,v,rate,lo in bands:
        # Use all pole heights and scales, even if some cuts are redundant.
        horiz={lo,F('2.45')}
        vert={u,v}
        for k in early:
            a,h=parameters(k)
            if lo<h<F('2.45'):horiz.add(h)
            if u<a<v:vert.add(a)
        part=[]
        for l,h in pairwise(sorted(horiz)):
            for x,y in pairwise(sorted(vert)):
                valid=[k for k in early if parameters(k)[0]>=y and parameters(k)[1]>=h]
                (z,s),k=max((margin(k,l,h,x,y)[0],k) for k in valid)
                assert z>F('.00017971')
                rects.append((k,l,h,x,y))
                part.append(z)
                print('early',k,*map(lambda f:show(f,6),(l,h,x,y)),'lower',show(z))
        check_rectangles('early '+show(u,3),(lo,F('2.45'),u,v),rects)
        print('   minimum',show(min(part)))
    print('early rows',dict(Counter(k for k,*_ in rects)))
    assert {k for k,*_ in rects}==set(early)
    return rects
def check_rows(tag,rows,q,goal,tight):
    vals=[]
    stations=0
    for k,l,h,u,v in rows:
        (value,S),n=margin(k,l,h,u,v,q,tight)
        assert value>F(goal),(k,show(value))
        vals.append((value,k,l,h,u,v,S))
        stations+=n
        print('Row',k,*map(lambda x:show(x,7),(l,h,u,v)),show(value),'at',show(S),'breaks',n)
        if n:
            edge=margin(k,l,h,u,v,q,tight,True)[0][0]
            if edge>value:
                print('  endpoint-only computation overstates by',show(edge-value))
    z,k,l,h,u,v,S=min(vals)
    print('PASS',tag,'minimum',show(z),k,'p,S above',show(l,7),show(u,7),'critical S',show(S),'interior breaks',stations)

def low24():
    rows=[]
    for line in [
        'q66 2.4494897 2.478 .059 .066',
        'p90 2.4494897 2.48 .066 .09',
        'q73 2.478 2.5 .059 .073',
        'j90 2.5 4 .059 .09',
        'j90 2.48 4 .073 .09',
        'i103 2.4494897 4 .09 .103',
        'i123 2.4494897 4 .103 .123'
    ]:
        k,*r=line.split()
        rows.append((k,*map(F,r)))
    domain=fs('2.4494897 4 .059 .123')
    check_rectangles('m24 through .123',domain,rows)
    check_rectangles('m24 through .123',domain,rows,'j90')
    check_rows('m24',rows,F(2),'.00035199',False)
    return rows
def windows():
    # Direct algebraic checks for Jaswal Table 2, assuming its angular exclusions.
    out=[]
    headers=json.loads((ROOT/'scalar/windows.txt').read_text())
    for filename,values in [('2.322-2.332','2.332 .084640 .021160 .011888'),
                            ('2.342-2.35194','2.35194 .073628 .018407 .009872')]:
        R,d,a,b=fs(values)
        data=headers[filename]
        print('Table 2',filename,data['sha256'])
        K=10**6
        assert data['units']==2**192 and data['n']==[24,1] and data['h']==[K,0]
        assert data['b']==[[K//2,K*R/4],[K*R/4,K//2]]
        assert data['w']==[[K*a,K*b],[0,0]]
        assert 2+F('.1105')<=F('2.11525') and F('.059')<d<F('.1105')
        assert a>=d/4 and d*(1+(4-R**2)/(4+2*d))<=2*R*b
        out.append(('J'+str(R),F('2.31'),R,F('.059'),d))
    return out
def middle():
    assert len(cuts)==36 and len(set(r[0] for r in cuts))==18
    rects=windows()+cuts
    domain=fs('2.31 2.45 .059 .1105')
    check_rectangles('middle and windows',domain,rects)
    for k in ('m370','tfar','x425',rects[0][0],rects[1][0]):
        check_rectangles('negative control',domain,rects,k)
    below=[k for k,l,*rest in cuts if l<F(doc(k)['lo'])]
    print('Rectangles reaching below lo (allowed):',len(below))
    check_rows('middle',cuts,F('2.406'),'.00001282',True)
def bands():
    return [fs(s) for s in ['.043 .049 .948 2.41188','.049 .050 .953 2.407','.050 .051 .959 2.402',
                             '.051 .053 .969 2.392','.053 .055 .979 2.382','.055 .057 .989 2.373','.057 .059 1 2.363']]
if __name__=='__main__':
    low24()
    early_cover(bands())
    middle()
