"""Exact row expansion and change to Bernstein form."""
from poly24 import P,X,Y,Z,Rat as F,verify_pd,permute,bigint,basis
from itertools import product
from pathlib import Path
import sys,json,time
from params import U as UU,c0,mix
from math import ceil
from scalar import a
root=Path(__file__).resolve().parent
from params import K
c=F(1,2)+a/4
M=[(0,0,0),(1,0,0),(0,1,0),(0,0,1),(2,0,0),(0,2,0),(0,0,2),(0,1,1),(1,0,1),(1,1,0)]
def build(data):
    J=data['scale'];D,nb,bc=data['degree'];A=data['F'];Q=data['Q']
    assert all(isinstance(data[key],int) for key in ['scale','L','V','m0','m1'])
    assert J>0 and len(A)==D+1 and 1<=D<=20 and 1<=nb<=D and 1<=bc<=D
    assert all(len(v)==2 for v in Q) and len(Q)<=2*D
    for v in Q+A:verify_pd(v)
    print('PD sizes',list(map(len,Q+A)))
    def chebs(x):
        b=F(data['basis_cap']);t=(2*x+1-b)/(1+b);v=[P(1),t]
        for j in range(2,D+1):v.append(2*t*v[-1]-v[-2])
        return v
    tx,ty=map(chebs,(X,Y))
    H=[P(1),Z-X*Y]
    for k in range(1,D):H.append(((2*k+1)*(Z-X*Y)*H[-1]-k*(1-X*X)*(1-Y*Y)*H[-2])/(k+1))
    diag=[P() for _ in M];cross=[P() for _ in M]
    # Base is index 0. In base coordinates X=01, Y=02, Z=12.
    for k,B in enumerate(A):
        blocks=[range(start,degree-k+1) for degree,start in [(D,0),(nb,int(k==0)),(bc,0)]]
        offsets=[0,len(blocks[0]),len(blocks[0])+len(blocks[1])]
        assert len(B)==sum(map(len,blocks))
        for s,r in product(range(3),repeat=2):
            def contract(t):
                return sum((tx[i]*sum((t[j]*B[offsets[s]+ii][offsets[r]+jj] for jj,j in enumerate(blocks[r])),P())
                            for ii,i in enumerate(blocks[s])),P())
            b=M[[0,2,1][s]]
            e=M[[0,2,1][r]]
            f=M[[0,3,1][r]]
            i=M.index(tuple(v+w for v,w in zip(b,e)))
            j=M.index(tuple(v+w for v,w in zip(b,f)))
            diag[i]+=contract(tx)*(1-X**2)**k
            cross[j]+=22*contract(ty)*H[k]
    # Univariate parts on edge opposite the base.
    edge=[P() for _ in M]
    u=[P(1),2*X]
    for j,B in enumerate(Q,1):
        if j>1:u.append(2*X*u[-1]-u[-2])
        v=u[j]/(j+1)
        edge[0]+=B[0][0]*(v+F(1,23))
        for i in (2,3):
            edge[i]+=B[0][1]*(v+F(1,23))
            edge[i+3]+=F(B[1][1],46)
        edge[7]+=B[1][1]*v
    if F(data.get('price',0)):
        from coeffs import coeff
        assert D>=8
        normal=(2*X+1-F('.514846'))/(1+F('.514846'))
        T=[P(1),normal]
        for i in range(2,17):T.append(2*normal*T[-1]-T[-2])
        edge[0]-=10*J*F(data['price'])*sum((v*k for v,k in zip(T,coeff(F(data['n'])))),P())
    # M=(u0-(1-u1-u2)/22)(m0+m1*(u1+u2))
    m0=data['m0'];m1=data['m1']
    for i,coef in enumerate([F(-m0,22),m0,F(m0-m1,22),F(m0-m1,22),0,F(m1,22),F(m1,22),F(m1,11),m1,m1]):
        edge[i]+=coef
    T=[P() for _ in M];U=[[P(),P(),P()] for _ in M]
    for i,m in enumerate(M):
        for h in range(3):
            b,t=(h+1)%3,(h+2)%3
            ix=M.index(tuple(m[(j-h)%3] for j in range(3)))
            iy=M.index(tuple(m[(h-j)%3] for j in range(3)))
            T[ix]+=permute(cross[i],[t,b,h])/(3*J)
            U[ix][t]+=diag[i]/(6*J)
            U[iy][b]+=diag[i]/(6*J)
            U[ix][h]+=edge[i]/(3*J)
    T[0]+=F(data['L'],J)
    if data.get('bonus',0):
        from triples import table
        assert D>=16 and data['bonus']==1
        T[0]+=F(10,3)*F(data['price'])*(P(table())-F('1.79764665e-6'))
    for j in range(3):
        T[1+j]+=F(data['V'],J)-F(20,69)*c0*a
        T[4+j]+=F(20,69)*c0*(F(3,4)/(UU-1))*a*a
        T[7+j]+=F(220,3)*mix
    return T,U

def coeff(poly,dd):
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
def nets(doc):
    T,U=build(doc)
    D,nb,bc=doc['degree'];d=max(nb,bc)
    for m,t in enumerate(T):
        if m in (1,2,3):
            # Split by which axis has large degree. No term is large in two axes.
            p=[P(),P(),P()]
            for ix,v in t.items():
                j=ix.index(max(ix))
                p[j][ix]=v
            for h,q in enumerate(p):
                dims=[D if i==h else d for i in range(3)]
                if q:yield m,dims,coeff(q,dims)
        else:
            dims=[D if not m else d]*3
            if t:yield m,dims,coeff(t,dims)
        for h,q in enumerate(U[m]):
            assert all(y==z==0 for x,y,z in q)
            dims=[2*D if j==h else 0 for j in range(3)]
            if q:yield m,dims,coeff(q,[2*D,0,0])
if __name__=='__main__':
    doc=json.loads((root/sys.argv[1]).read_text())
    for m,dims,p in nets(doc):print(m,dims,len(p),max(map(abs,p)).bit_length())
