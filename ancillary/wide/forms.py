"""Symbolic AAA and AAP rows. Exact Bernstein conversion."""
from check import P,X,Y,Z,Rat as F,verify_pd,permute,bigint,basis
from itertools import product
from pathlib import Path
from functools import lru_cache
import sys,json,time
root=Path(__file__).resolve().parent
K=1<<32
M=[(0,0,0),(1,0,0),(0,1,0),(0,0,1),(2,0,0),(0,2,0),(0,0,2),(0,1,1),(1,0,1),(1,1,0)]
def check(d):
    D,nb,bc,dp,pc,pn=d['degrees']
    assert 0<D<=20 and all(1<=v<=D for v in (nb,bc,dp,pc,pn)) and pn<=pc
    assert len(d['F'])==D+1 and len(d['A'])==pc+1
    assert 0<len(d['Q'])<=40 and all(len(v)==3 for v in d['Q'])
    assert len(d['marginals'])==8 and all(1<=v<=40 for v in d['marginals'][:4]) and d['marginals'][4:]==[-1]*4
    assert isinstance(d['scale'],int) and d['scale']>0 and all(isinstance(x,int) for x in d['free'])
    assert F(d['s'])>0 and F(d['sp'])>0
    for k in ('Q','F','A'):
        for v in d[k]:verify_pd(v)
        print(k,'positive pivots',list(map(len,d[k])))
@lru_cache(None)
def chebs(cap,n):
    t=(2*X+1-cap)/(1+cap);v=[P(1),t]
    for j in range(2,n+1):v.append(2*t*v[-1]-v[-2])
    return v
def build(d,f):
    J=d['scale'];D,nb,bc,dp,pc,pn=d['degrees']
    a=F(d['delta']);U=F(d['R'])**2
    T=[P() for _ in M]; V=[[P(),P(),P()] for _ in M]
    # tx, ty in the coordinates X (base to first neighbour), Y (to second).
    H=[P(1),Z-X*Y]
    for k in range(1,D):H.append(((2*k+1)*(Z-X*Y)*H[-1]-k*(1-X*X)*(1-Y*Y)*H[-2])/(k+1))
    cap=lambda pole:F(d['sp' if pole else 's'])
    unity=M[0]
    def mark(i):return M[1+i] if not (i==2 and f) else None
    def idx(u,v):
        return M.index(tuple(x+y for x,y in zip(u,v)))
    for l in range(3):
        i,j=(l+2)%3,(l+1)%3
        pa,pb,pcc=[f*(h==2) for h in (l,j,i)]
        # Tensors in t0,t1,t2. Univariates are stored in formal coordinate X, by axis.
        for k,B in enumerate(d['A' if pa else 'F']):
            def leg(h):
                pol=f*(h==2)
                starts=[];off=0
                for r,deg in enumerate(d['degrees']):
                    if (r>=4)!=pa:continue
                    rg=range(int(r in (1,3,5) and not k),deg-k+1)
                    m=[unity if not pol else None,mark(h),mark(l) if not pol else None,unity if pol else None,unity,mark(h)][r]
                    if m is not None and rg:starts.append((m,off,rg))
                    off+=len(rg)
                assert off==len(B)
                return starts,chebs(cap(pa or pol),D)
            Lx,tx=leg(j); Ly,ty=leg(i)
            def contract(left,right,tx0,ty0,is_diag,axis,coef):
                if not coef:return
                poly=(1-X*X)**k if is_diag else H[k]
                for m,off,rg in left:
                    for n,off2,rg2 in right:
                        z=idx(m,n)
                        g=sum((tx0[r]*sum((ty0[t]*B[off+b][off2+c] for c,t in enumerate(rg2)),P()) for b,r in enumerate(rg)),P())
                        g=g*poly*coef
                        if is_diag:V[z][axis]+=g
                        else:T[z]+=permute(g,[i,j,l])
            contract(Lx,Lx,tx,tx,True,i,F(1,6) if not f else F(pa+pb,46))
            contract(Ly,Ly,ty,ty,True,j,F(1,6) if not f else F(pa+pcc,46))
            contract(Lx,Ly,tx,[permute(t,[1,0,2]) for t in ty],False,0,F(22,3) if not f else F(1))
        def add(r,g):V[M.index(r)][l]+=g
        # Global pair terms on the edge opposite l.
        r0,r1=P(1),2*X
        for k,B in enumerate(d['Q'],1):
            h=r1/(k+1);r0,r1=r1,2*X*r1-r0
            if not f:
                add(unity,(h+F(1,23))*B[0][0]/3)
                for v in [i,j]:
                    add(mark(v),(h+F(1,23))*B[0][1]/3)
                    add(M[v+4],F(B[1][1],138))
                add(M[7+l],h*B[1][1]/3)
            elif not pa:
                add(unity,h*B[0][2]/23+F(B[2][2],552))
                add(mark(1-l),h*B[1][2]/23)
        # Mark moments and transfers. Zero pole mark.
        mv=d['marginals'];C=chebs(cap(pb+pcc),max(mv))
        pol=[];off=2
        for h,deg in enumerate(mv):
            rg=range(int(h<2),deg+1)
            pol.append(sum((d['free'][off+b]*C[r] for b,r in enumerate(rg)),P()))
            off+=len(rg)
        assert off==len(d['free'])
        if not f or pa:
            G=F(1) if pa else F(-1,3)
            add(unity,G*pol[0])
            for v in [i,j]:
                add(mark(v),G*pol[1]);add(M[4+v],G*pol[2])
            add(M[7+l],G*pol[3])
        if not pa:
            r,rr=(pol[4]/3,pol[5]/3) if not f else (pol[6],pol[7])
            n=22+f
            add(unity,-r/n)
            add(mark(l),r)
            for v in [i,j]:
                if f and v==2:continue
                add(mark(v),(r-rr)/n)
                add(M[4+v],rr/n)
                add(M[7+3-l-v],rr)
            if not f:add(M[7+l],2*rr/n)
    T[0]+=d['free'][f]
    T=[t/J for t in T]; V=[[v/J for v in row] for row in V]
    if not f:
        for i in range(3):
            T[1+i]-=F(20,69)*F(d['v0'])*a
            T[4+i]+=F(20,69)*F(d['v1'])*a*a
    else:
        assert all(not t and not any(v) for m,t,v in zip(M,T,V) if m[2])
    return T,V
def coeff(poly,dd,c):
    A,D=bigint(poly)
    for n in dd:
        mat,den=basis(1+c,n)
        B={}
        for (p,q,r),v in A.items():
            assert p<=n
            for i in range(n+1):
                u=(q,r,i);B[u]=B.get(u,0)+v*mat[p,i]
        A=B;D*=den
    return [-((-A.get(t,0)*K)//D) for t in product(*(range(n+1) for n in dd))]
def nets(doc,f):
    from higher import width
    T,V=build(doc,f)
    c=F(11,16) if f else width(doc['limit'])-1
    # Change normalized marks delta/a to y=10 delta.
    for k,m in enumerate(M):
        v=(10*F(doc['delta']))**sum(m)
        T[k]=T[k]/v
        V[k]=[z/v for z in V[k]]
    for m,t in enumerate(T):
        # For linear marks split by the largest degree. Keep low powers separate.
        buckets=[P(),P(),P()] if 1<=m<=3 else [P()]
        for powers,v in t.items():
            j=powers.index(max(powers)) if len(buckets)>1 else 0
            buckets[j][powers]=v
        for q in buckets:
            if not q:continue
            dims=list(map(max,zip(*q)))
            yield m,dims,coeff(q,dims,c)
        for h,q in enumerate(V[m]):
            if not q:continue
            assert all(y==z==0 for x,y,z in q)
            n=max(x for x,y,z in q)
            dims=[n if j==h else 0 for j in range(3)]
            yield m,dims,coeff(q,[n,0,0],c)
if __name__=='__main__':
    doc=json.loads((root/sys.argv[1]).read_text())
    check(doc)
    for f in (0,1):
        R=list(nets(doc,f))
        print('pole',f,'count',len(R),'net length',sum(len(p) for m,ds,p in R),'total bits',sum(max(map(abs,p)) for m,ds,p in R).bit_length())
