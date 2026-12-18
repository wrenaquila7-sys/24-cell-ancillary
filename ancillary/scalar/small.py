"""Check the near-branch scalar implications and projection bound by exact elimination."""
from univariate import *
from itertools import product,combinations
def roots():
    return list(product((-1,1),repeat=4))+[tuple(2*s*(t==j) for t in range(4))
                                           for j in range(4) for s in (1,-1)]
def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))
def rank_psd(A):
    # fraction-free symmetric Schur complement, allowing zero pivots with zero row
    n=len(A)
    prev=1
    count=0
    for j in range(n):
        v=A[j][j]
        assert v>=0
        if v==0:
            assert not any(A[j][j:])
            continue
        count+=1
        for k in range(j+1,n):
            for l in range(k,n):
                x=v*A[k][l]-A[j][k]*A[j][l]
                q,r=divmod(x,prev)
                assert r==0
                A[k][l]=A[l][k]=q
        prev=v
    return count
def contacts():
    U=roots()
    assert len(set(U))==24 and {dot(r,r) for r in U}=={4}
    adj=[{j for j in range(24) if dot(u,U[j])==2} for u in U]
    assert all(len(n)==8 for n in adj)
    assert all(tuple(map(sum,zip(*(U[j] for j in a))))==times(4,r) for a,r in zip(adj,U))
    E=[(i,j) for i,j in combinations(range(24),2) if j in adj[i]]
    assert len(E)==96
    assert all(len(adj[i]&adj[j])==3 for i,j in E)
    assert not any(all(j in adj[i] for i,j in combinations(sub,2)) for sub in combinations(range(24),4))
    # Hexagon in each span. Doubled roots are closed under antipodes and
    # difference of adjacent roots.
    groups={}
    A=[]
    for i,j in E:
        a,b=U[i],U[j]
        diff=tuple(x-y for x,y in zip(a,b))
        group=frozenset(U.index(times(s,x)) for s,x in product((1,-1),(a,b,diff)))
        row=[0]*96
        row[i*4:i*4+4]=[2*y-x for x,y in zip(a,b)]
        row[j*4:j*4+4]=[2*x-y for x,y in zip(a,b)]
        groups.setdefault(group,[]).append(row)
        A.append(row)
    assert len(groups)==16
    for g,M in groups.items():
        assert len(g)==len(M)==6 and all(sum(x)==0 for x in zip(*M))
    # 4M=A. Orthogonal basis of radial displacements and infinitesimal rotations.
    N=[]
    for i,u in enumerate(U):
        N.append([0]*(4*i)+list(u)+[0]*(92-4*i))
    for j,k in combinations(range(4),2):
        N.append([u[j]*(a==k)-u[k]*(a==j) for u in U for a in range(4)])
    assert all(dot(v,w)==0 for v,w in combinations(N,2))
    assert [dot(v,v) for v in N]==24*[4]+6*[48]
    assert all(dot(v,w)==0 for v,w in product(A,N))
    # 48(M^T M-I+Pi_N) is positive semidefinite.
    AT=list(zip(*A))
    RT=list(zip(*N[:24]))
    QT=list(zip(*N[24:]))
    B=[[3*dot(AT[i],AT[j])+12*dot(RT[i],RT[j])+dot(QT[i],QT[j])-48*(i==j)
            for j in range(96)] for i in range(96)]
    rank=rank_psd(B)
    print('PASS 96 edges, 16 zero-sum hexagons, no K4, 30 orthogonal null vectors')
    print('PSD 48(M^T M - I + orthogonal projection), rank of residual',rank)
def scalar():
    S,b,c=fs('.018 .135 .5045')
    assert c==F(1,2)+S/4 and S<b*b
    h1,h2=fs('1.1548 1.1582')
    assert 3*h1*h1>4 and h2*h2*(1-c*c)>1
    eta=(h1+h2)*S/8
    cs=s_up(3)*eta/(6*(1+eta/PIHI))
    assert F(1,2)+cs<F(1003,2000)
    D=F(3,5)+s_up(24)*eta
    assert D<F('.626') and D*D<F(3,4) and c<F(318,625)
    assert F('.0598')<F('.245')**2
    print('Contraction cosine excess <',show(cs+F(1,10**14)),'original matching error <',show(D+F(1,10**14)))
    assert F('2.536')**2>6*F(15,14)
    for x in fs('.04 .245'):
        assert x*(sq(1-x*x/4)-F('2.536')*x)>s_up(3)*S
    x=F('.04')
    assert sq(1-x*x/4)-F('2.536')*x>s_up(3)/2
    print('PASS D<=2S')
    # Covering, truncation and angular constraints for positive S.
    Rmin=sq(2-b)
    assert Rmin/2>F('.68') and s_up(2)/2-Rmin/2<F('.03')
    assert (1-(4*Rmin**2-4)/(2+S)**2)/(4*Rmin)<F('.1')
    assert F('2.1')*b<sq(3)/4 and 10*b<4
    assert b<1 and 4*S<1
    assert 3*c*c<1 and F(1,2)-s_up(2)*2*S>0 and c*s_up(2)<1
    assert 12/(1+sq(1-2*b))**4<F('1.14')
    assert 24*PIHI*F(4,9)/(2*sq(3))<F('9.68')
    assert (1+S/2)**2+F(1,3)<Rmin**2
    assert (1+c)/2<F('.76') and 2*PILO/(9*s_up(3))>F('.403') and 3*F('.403')*F('.76')<F('.92')
    # H^2 lower bound and triple derivative estimate. Local variable S=t*.018.
    one=(F(1),)
    u=(F(1,2),S/4)
    num=minus(one,times(F(4,3),u))
    den=minus(one,times(F(4,3),prod(u,u)))
    low=(F(1,6),-5*S/16)
    g=minus(prod(num,num),prod(den,low))
    j=minus(prod(minus(one,prod(u,u)),low),(F(1,8),-F('2.3')*S/8))
    k=minus(prod(prod((1,F('1.5')*S),(1,F('1.5')*S)),(1,-F('2.3')*S)),one)
    for p in (g,j,k):assert p[0]==0 and positive(p[1:])
    assert (F(2,9)+F(5,16))*b<F('.1')
    assert F('1.8')**2*b<F('.6')
    l=(1,-F('1.5')*b)
    # For all 0<=sqrt(S)<=.135 the final bracket is positive by Bernstein signs.
    net=minus((F('1.2'),),prod((0,b),plus((F('2.66'),),times(F('9.68'),prod(l,l)))))
    assert positive(net)
    print('PASS truncation, gain and derivative substitutions. Final bracket minimum >=',show(min(bern(net))))
if __name__=='__main__':
    contacts()
    scalar()
