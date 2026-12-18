"""Check ordinary and mixed domains for the separate pole. No mixed lens credit."""
import forms
from higher import *
from verify_vol import pi,cap,directed
def prove(path,flags):
    assert flags==[1,0]
    print('certificate',path.name,'sha256',__import__('hashlib').sha256(path.read_bytes()).hexdigest())
    start=time.monotonic()
    d=json.loads(path.read_text())
    forms.check(d)
    assert d['N']==24 and K==forms.K
    m=d['limit'];a=Rat(d['delta'])
    e=Rat(d['e']);h=Rat(d['hi'])
    assert a==Rat(m,1000) and 2<=h<=Rat('2.45') and a<=Rat('.4')
    assert h/4+e<=Rat(11,16) and e>=a*(1+(4-h*h)/(4+2*a))/(2*h)
    hcos=ceil(h/4*10**8);eslope=ceil(e/(10*a)*10**8)
    U,rows,pay=geometry(d)
    tbl=[x for row in rows for x in row]
    for f in flags:
        buf=[]
        for i,ds,co in forms.nets(d,f):
            assert all(abs(x)<2**56 for x in co)
            buf.extend([i,*ds,*co])
        print('net length',len(buf),'pole',f,'elapsed',time.monotonic()-start,flush=True)
        params=[d['degrees'][0],m,d['rate'],K,2,len(pay)-1,float(U),f*hcos,f*eslope]
        query=' '.join(map(str,params+tbl+pay+[len(buf)]+buf))+'\n'
        status=subprocess.run([str(ROOT/'pole'),'160000','12000000'],input=query,text=True).returncode
        assert status==0
    base=(pi**2*U**2/2-24*cap(1,U)+Rat(138,5)*Rat(sum(d['free'][:2]),d['scale'])).l-8
    print('PASSED',path.name,'flags',flags,'elapsed',time.monotonic()-start,'inner base',directed(base),'plus penalty',d['pen'],'lambda',d['lam'])
if __name__=='__main__':prove(ROOT/sys.argv[1],list(map(int,sys.argv[2] if len(sys.argv)>2 else '10')))
