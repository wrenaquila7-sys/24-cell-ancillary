"""Combine the separately justified implications. Test all boundaries and open intervals."""
from poles import *

def full():
    small=[('SMALL',*fs('2.31 4 0 .018'))]
    near=[('price1',*fs('2.31 4 .018 .031')),('price2',*fs('2.31 4 .031 .043'))]
    near += [('exclude',F('2.31'),p,x,y) for x,y,k,p in bands()]
    near += early_cover(bands())
    near += [('two_lenses',*fs('2.45 2.455 .043 .050')),
             ('far',*fs('2.455 4 .043 .050')),('final',*fs('2.45 4 .050 .059'))]
    shell=low24()
    # L6 represents sqrt(6) in the ordering. For prefixes the arithmetic
    # actually works all the way down to that rational cutoff.
    assert F('2.4494897')<L6<H6<F('2.45')
    Smax=24*F('.33')
    shell.append(('prefix',L6,TOP,F('.123'),Smax))
    r=small+near+shell+windows()+cuts
    for rowset in ('x33a x35b x38a x41a x45a','t32a t34a t36a t40b t45a'):
        s=F('2.31')
        chain=[]
        for k in rowset.split():
            h=F(doc(k)['hi'])
            assert s<h
            chain.append((k,s,h,F('.1105'),Smax))
            s=h
        assert s>=H6
        is_x=rowset.startswith('x')
        domain=(F('2.31'),TOP,F(0) if is_x else F('.16'),24*F('.16') if is_x else Smax)
        check_rectangles('combined '+rowset[0],domain,r+chain)
        for k in ['prefix',chain[-1][0]]+(['two_lenses'] if is_x else []):
            check_rectangles('combined',domain,r+chain,k)

if __name__=='__main__':full()
