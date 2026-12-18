"""Check the four 28-site rows with the wide angular checker."""
from higher import *
def single(data,U):
    from verify_vol import I,pi,cap,directed
    maxd=Rat(data['limit'],1000)
    c,a,b=[Rat(data[k]) for k in ['c','v0','v1']]
    g=I(8).sqrt()-2
    assert 0<c<Rat('.22') and a>b*maxd>0
    minroot=(I(U-(1+maxd/2)**2)).sqrt().l
    assert 2-U>0 and pi.h*(2*(1+maxd/2)**2-U)/(2*minroot)<9 and 6*c/g.l**3<9
    # G'(t) is cap area minus 3c/g times (1-t/g)^2.
    # Thus |G'''|<9 and |(G(t)/t)''|<3 everywhere including zero.
    @lru_cache(None)
    def lt(t):
        if t:
            q=(cap(1,U)-cap(1+t/2,U)-c*(1-(1-t/g)**3))/t
        else:
            q=2*pi*(U-1)*I(U-1).sqrt()/3-3*c/g
        return q.l-a+b*t
    def rec(x,y,l):
        m=min(lt(x),lt(y))
        assert m>0 and l<24
        if m>3*(y-x)**2/8:return m-3*(y-x)**2/8
        h=(x+y)/2
        return min(rec(x,h,l+1),rec(h,y,l+1))
    print('Net gain over quadratic, per excess >=',directed(rec(Rat(0),maxd,0)),lt.cache_info())
    # Shell after 28, d >= 2 + low. For E-row use G>=0 on [0,.10].
    low={Rat('.1'):Rat('.3'),Rat('.14'):Rat('.22'),Rat('.182'):Rat('.1'),Rat('.207'):Rat(0)}[c]
    assert {Rat('.1'):450,Rat('.14'):300,Rat('.182'):220,Rat('.207'):100}[c]==data['limit']
    y=max(low,Rat('.1')); t=2+y
    if not low:assert cap(1,U).h<c and maxd>=y
    assert 3*(2+g.l)*t-t*t>8*U and 3*(2+g.l)>2*Rat('2.52')
    assert cap(t/2,U).h<c*(1-y/g.l)**3
    print('d28 in',2+low,2+maxd,'later cuts paid using c =',c)
def geometry(data):
    from verify_vol import pi,radical
    N,m,rate=data['N'],data['limit'],data['rate']
    assert all(type(x)==int for x in (N,m,rate)) and N==28 and 100<=m<=450 and 280<=rate<=351
    U,c,R=Rat('1.5876'),Rat('.659858'),Rat(data['H'])
    assert pi.l*U**2/12>c
    t=Rat('.44'); fourth=(1+t)**5*(1-t); f=(1-Rat('1.5')*t)/(1-t*t)
    assert 0<t*f<1 and fourth*(1-t*f)**4<Rat('1.1115')**4 and fourth*f**4<Rat('.5754')**4
    delta=Rat(m,1000); b=Rat(rate,1000)
    assert (6+2*delta)/(4*(2+delta)**2)>=b and b*delta<Rat(1,4)
    xmax=Rat(1,2)+delta/2-b*delta**2
    assert xmax<=width(m)-1 and (1+xmax)/(1-xmax)<=R<6
    assert (1+delta/2)**2<U and (1+delta/2)*xmax<1
    single(data,U)
    triple=Rat(data['tc'])
    # Vertices of the octahedron ||x-.5||_1<=.1752 and det concavity to the power 1/3.
    for x in [Rat('.5')-Rat('.1752'), Rat('.5')+Rat('.1752')]:
        g=1-x*x-Rat(1,2)+x/2
        assert abs(x)<1 and g>0 and Rat(16,105)/radical(g)[0]<triple
    pay=[0]*8761
    for i in range(8761):
        u=Rat(i,100000)
        pay[i]=ceil(K*Rat(10*(N-2),3)*triple*u**3*radical(u)[1])
    return U,table(U,c,R),pay
def run(path):
    print('certificate',path.name,'sha256',__import__('hashlib').sha256(path.read_bytes()).hexdigest())
    start=time.monotonic()
    data=json.loads(path.read_text())
    assert 'R' not in data and 'k' not in data
    data.update(mode=2,pen='0',lam='0')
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
