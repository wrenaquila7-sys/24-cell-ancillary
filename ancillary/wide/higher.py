"""Variable-radius dual checker. Exact polynomial construction, upper Bernstein nets and linear minorants.
Python standard library. The companion C++20 binary handles subdivision.
"""
from check import *
from math import ceil
from os import environ
K=2**32
M=[(0,0,0),(1,0,0),(0,1,0),(0,0,1),(2,0,0),(0,2,0),(0,0,2),(0,1,1),(1,0,1),(1,1,0)]
def buildrad(data):
    # First separate pure univariate diagonal from the lower-degree mixed kernel.
    scale=data['scale'];D,nb,bc=data['degree'];F=data['F']
    assert isinstance(scale,int) and scale>0 and len(F)==D+1 and 1<=D<=16
    assert -1<=nb<=D and -1<=bc<=D
    for a in F:verify_pd(a)
    print('PD matrices',list(map(len,F)))
    def chebs(x):
        b=Rat(data['basis_cap']);t=(2*x+1-b)/(1+b);v=[P(1),t]
        for j in range(2,D+1):v.append(2*t*v[-1]-v[-2])
        return v
    tx,ty=map(chebs,(X,Y))
    H=[P(1),Z-X*Y]
    for k in range(1,D):
        H.append(((2*k+1)*(Z-X*Y)*H[-1]-k*(1-X*X)*(1-Y*Y)*H[-2])/(k+1))
    diag=[P() for _ in M];cross=[P() for _ in M]
    # Mark order at this base is (base,b,c). Contact coordinates X=ab, Y=ac, Z=bc.
    for k,A in enumerate(F):
        blocks=[range(max(0,md-k+1)) for md in [D,nb,bc]]
        offsets=[0,len(blocks[0]),len(blocks[0])+len(blocks[1])]
        assert len(A)==sum(map(len,blocks))
        for s in range(3):
            for r in range(3):
                def product(ty):
                    return sum((tx[i]*sum((ty[j]*A[offsets[s]+i][offsets[r]+j] for j in blocks[r]),P()) for i in blocks[s]),P())
                a=M[[0,2,1][s]]
                e=M[[0,2,1][r]]
                f=M[[0,3,1][r]]
                i=M.index(tuple(v+w for v,w in zip(a,e)))
                j=M.index(tuple(v+w for v,w in zip(a,f)))
                diag[i]+=product(tx)*(1-X**2)**k
                cross[j]+=(data['N']-2)*product(ty)*H[k]
    # Average over 3 choices of base. diag for b and diag for c get weight 1/2 each.
    T=[P() for _ in M];U=[[P(),P(),P()] for _ in M]
    for i,m in enumerate(M):
        for a in range(3):
            b,c=(a+1)%3,(a+2)%3
            ix=M.index(tuple(m[(j-a)%3] for j in range(3)))
            iy=M.index(tuple(m[(a-j)%3] for j in range(3)))
            T[ix]+=permute(cross[i],[c,b,a])/(3*scale)
            U[ix][c]+=diag[i]/(6*scale)
            U[iy][b]+=diag[i]/(6*scale)
    T[0]+=Rat(data['L0'])
    for j in range(3):
        k=Rat(20,3*(data['N']-1))
        v,z=Rat(data['v0']),Rat(data['v1'])
        T[1+j]-=k*v/10
        T[4+j]+=k*z/100
    return T,U
def table(U,c,R,A=Rat('1.1115'),B=Rat('.5754'),extra=0):
    p=c*Rat(10,3)
    for i in range(513):
        t=Rat(i,2048);q=p*2*t**3;r=3*p*t*t+q*B/4
        z=t*Rat('1.36')
        r+=5*p*extra*z**4
        row=[q*A+4*p*extra*z**5+r*(2/U-1),q*B-r,r/(10*U),r*(1+R)/(800*U),r*(2-2*R)/(800*U)]
        yield [ceil(K*x) for x in row]
def width(m):
    return Rat(13,8) if m<=300 else Rat(53,32) if m<=400 else Rat(27,16)
def single(data,U):
    from verify_vol import I,pi,cap
    g=I(8).sqrt()-2
    t,c,v0,v1,pen,lam=(Rat(data[k]) for k in ('t0','c','v0','v1','pen','lam'))
    assert 0<t<=Rat(45,100) and 0<=c and 0<=pen
    L=cap(1,U)-cap(1+t/2,U)-c*(1-(1-t/g)**3)
    u=I(U-(1+t/2)**2)
    v=2*pi*u*u.sqrt()/3-3*c/g*(1-t/g)**2
    # (L/x) has increasing second derivative. Its tangent is below at 0.
    assert (2*pi/3*(U-1)*I(U-1).sqrt()-3*c/g).l>=(2*L/t-v).h
    assert v0+pen<=(2*L/t-v).l and v1+pen*lam>=((L/t-v)/t).h
    return True
def variance():
    # Check the bound on the second derivative after squaring.
    p=(12*X**2-16*X+7)**2-Rat(81,25)*(1-X**2)**5*(1+X)**4
    for i in range(7):
        # x=(i+t)/10
        z=sum((q*((X+i)/10)**j for (j,_,_),q in p.items()),P())
        n=max(j for j,_,_ in z)
        assert all(sum(z.get((j,0,0),0)*Rat(comb(h,j),comb(n,j)) for j in range(h+1))>0 for h in range(n+1))

def triple_pay(U,N):
    from verify_vol import radical
    u=U-Rat('1.5')
    assert 0<u<=Rat('.17')
    assert Rat(16,33)*Rat(19,60)*15<=Rat('2.304')
    pay=[]
    m=ceil(u*100000)
    # reverse order for indexing by m-floor(50000 s), clamp to 0
    for i in range(m,-1,-1):
        z=Rat(i,50000)
        y=min(2*u,z+Rat(1,50000))
        g=Rat(1,2)-y/2-y**2
        assert g>0
        if z>=2*u:pay.append(0);continue
        # s >= z. The square root deficit is bounded above by D.
        D=u-(1-u+z/2)**2*z/2
        assert 0<D<=u
        a=Rat(16,105)*D**3*radical(D/g)[1]*(1-Rat(4,3)*D+Rat('2.304')*D*D)
        pay.append(ceil(K*Rat(10*(N-2),3)*a))
    return pay

def geometry(data):
    from verify_vol import pi,radical
    from itertools import product
    N=data['N']; m=data['limit']; mode=data['mode']; rate=data['rate']
    assert all(type(x)==int for x in (N,m,mode,rate)) and 20<=N<=27 and 100<=m<=450 and mode==2
    assert 280<=rate<=355
    U,c=Rat(data.get('R','1.26'))**2,Rat(data.get('k','.659858'))
    R=Rat(data['H'])
    single(data,U)
    assert pi.l*U**2/12>c>0
    t=Rat('.44'); fourth=(1+t)**5*(1-t); f=(1-Rat('1.5')*t)/(1-t*t)
    assert 0<t*f<1 and fourth*(1-t*f)**4<Rat('1.1115')**4 and fourth*f**4<Rat('.5754')**4
    delta=Rat(m,1000); b=Rat(rate,1000)
    assert (6+2*delta)/(4*(2+delta)**2)>=b and b*delta<Rat(1,4)
    xmax=Rat(1,2)+delta/2-b*delta**2
    assert xmax<=width(m)-1 and (1+xmax)/(1-xmax)<=R
    assert (1+delta/2)**2<U and (1+delta/2)*xmax<1
    if 'R' in data:
        variance()
        a,A,B=(Rat(data[k]) for k in ('anchor','a','b'))
        assert 0<a<=Rat('.6') and xmax<=Rat('.7') and min(A,B,c)>0
        f=(1-Rat('1.5')*a)/(1-a*a)
        v=(1+a)**5*(1-a)
        assert 0<a*f<1 and v*(1-a*f)**4<=A**4 and v*f**4<=B**4
        return U,table(U,c,R,A,B,Rat('.03375')),triple_pay(U,N)
    pay=[0]*8761
    if mode:
        triple=Rat(data["tc"])
        assert U-Rat('1.5')==Rat('.0876') and Rat('.5')-2*Rat('.0876')==Rat('.3248')
        for x,y,z in [(Rat(t),Rat(1,2),Rat(1,2)) for t in [".3248",".6752"]]:
            g=1-x*x-y*y-z*z+2*x*y*z
            assert g>0 and Rat(16,105)/radical(g)[0]<triple
        for i in range(8761):
            u=Rat(i,100000)
            pay[i]=ceil(K*Rat(10*(N-2),3)*triple*u**3*radical(u)[1])
    return U,table(U,c,R),pay
# Split nonconstant mark nets by degree.
from itertools import product
def coeff(poly,dd,L):
    A,D=bigint(poly)
    for n in dd:
        mat,den=basis(L,n)
        B={}
        for (p,q,r),v in A.items():
            assert p<=n
            for i in range(n+1):
                u=(q,r,i);B[u]=B.get(u,0)+v*mat[p,i]
        A=B;D*=den
    return [-((-A.get(t,0)*K)//D) for t in product(*(range(n+1) for n in dd))]
def nets(data):
    L=width(data["limit"])
    T,U=buildrad(data);D,nb,bc=data['degree'];d=max(nb,bc)
    for m,t in enumerate(T):
        if m in (1,2,3):
            p=[P(),P(),P()]
            for ix,v in t.items():
                j=ix.index(max(ix));p[j][ix]=v
            for h,q in enumerate(p):
                dims=[D if i==h else d for i in range(3)]
                if q:yield m,dims,coeff(q,dims,L)
        else:
            dims=[D if not m else d]*3
            if t:yield m,dims,coeff(t,dims,L)
        for h,q in enumerate(U[m]):
            assert all(y==z==0 for x,y,z in q)
            dims=[2*D if j==h else 0 for j in range(3)]
            if q:yield m,dims,coeff(q,[2*D,0,0],L)
def run(path):
    print('certificate',path.name,'sha256',__import__('hashlib').sha256(path.read_bytes()).hexdigest())
    start=time.monotonic()
    data=json.loads(path.read_text())
    assert all(isinstance(data[k],str) for k in ('pen','L0','basis_cap'))
    N=data['N']; m=data['limit']; A=Rat(data['L0']);pen=Rat(data['pen'])
    U,rows,pay=geometry(data)
    print('N',N,'maximal push',m,'U',U,'L0',A,'penalty',pen)
    buf=[]
    for i,dims,co in nets(data):
        assert all(abs(x)<2**56 for x in co)
        buf.extend([i,*dims,*co])
    print('net length',len(buf),'elapsed',time.monotonic()-start,flush=True)
    query=' '.join(map(str,[data['degree'][0],m,data['rate'],K,data['mode'],len(pay)-1,float(U),0,0]+[x for row in rows for x in row]+pay+[len(buf)]+buf))+'\n'
    status=subprocess.run([str(ROOT/'pole'),'180000','12000000'],input=query,text=True).returncode
    assert status==0
    from verify_vol import pi,cap,directed
    base=(pi**2*U**2/2-N*cap(Rat(1),U)+Rat(N*(N-1),20)*A).l-8
    print('PASSED',path.name,'elapsed',time.monotonic()-start,'base after count >=',directed(base+(N-24)*Rat(data['c'])),'plus penalty',pen,'lambda',data['lam'])
if __name__=='__main__':run(ROOT/sys.argv[1])
