"""Universal support and coefficient identities for ordinary finite-x D1 poles."""
from d1_horizontal_upper import universal_rows


def coefficients(ring,f,number=5):
    raw={}
    for e,c in f.to_dict().items():
        raw.setdefault(e[:number],{})[(0,)*number+e[number:]]=c
    return {e:ring.from_dict(c) for e,c in raw.items()}


def main(slope=0):
    C,rows=universal_rows(with_last=True,slope=slope)
    u,v,s,t,g,A,B,k,l,*_=C.gens()
    a,b=A-2*k,B-2*l
    beam=B+slope*A
    zero=C.constant(0)
    def quo(f,d):
        q,r=divmod(f,d)
        assert not r
        return q
    n=quo(-2*rows[5].derivative(3).subs({0:0,1:0}),beam)
    assert n.degrees()[:5]==(0,0,0,0,0)
    l6,l5,l3=rows[2:5]
    combo=l3-(B-l)*l6-(A-k)*l5
    assert combo.derivative(4)==beam*n**3*(n-b*u-a*v)
    ct=coefficients(C,combo)
    assert set(ct)=={(0,0,0,0,1),(1,0,0,0,1),(0,1,0,0,1),
                     (1,1,0,0,0),(1,0,0,0,0),(0,1,0,0,0),(0,0,0,0,0)}
    assert ct[1,1,0,0,0]==4*beam*n**3/3
    D=coefficients(C,rows[5])
    assert D[0,0,0,1,0]==-beam*n/2
    assert rows[0].derivative(3)==-beam*u/2 and rows[1].derivative(3)==-beam*v/2
    high=[
        {(2,0,0),(1,1,1),(1,1,0),(1,0,2),(1,0,1),(1,0,0),
         (0,2,0),(0,0,3),(0,0,2),(0,0,1),(0,0,0)},
        {(2,0,0),(1,1,0),(1,0,0),(0,1,2),(0,1,1),(0,1,0),
         (0,0,3),(0,0,2),(0,0,1),(0,0,0)}]
    if slope:
        high[1].add((1,1,1))
    for i,r in enumerate(rows[:2]):
        cc=coefficients(C,r.subs({3:0}),3)
        assert set(cc)==high[i]
        assert cc[0,0,3]==-5*beam*(a if i==0 else b)/16
        assert cc[2,0,0]==-beam*(A-k if i==0 else B-l)/6
        if i==0:assert cc[0,2,0]==beam/6
    F=v*rows[0]-u*rows[1]
    assert l6.derivative(4)==beam*n**3*u and l5.derivative(4)==beam*n**3*v
    for L,m,d in [(l6,u,a),(l5,v,b)]:
        f=coefficients(C,L.subs({4:0}),3)
        assert f[2,2,0]==4*beam*n*d/9
        assert f[1,1,1]==beam*n**2*d/3
        assert f[0,0,2]==3*beam*n**3*d/8
        if m==u:
            assert f[2,1,0]==-10*beam*n**2/9 and f[1,0,1]==-5*beam*n**3/6
            allowed={(2,2,0),(2,1,0),(1,1,1),(1,1,0),(1,0,1),(1,0,0),
                     (0,0,2),(0,0,1),(0,0,0)}
        else:
            assert f[1,2,0]==-10*beam*n**2/9 and f[0,1,1]==-5*beam*n**3/6
            allowed={(2,2,0),(1,2,0),(1,1,1),(1,1,0),(0,1,1),(0,1,0),
                     (0,0,2),(0,0,1),(0,0,0)}
        assert set(f)==allowed
    ff=coefficients(C,F,3)
    assert ff[1,0,3]==5*beam*b/16 and ff[0,1,3]==-5*beam*a/16
    assert ff[3,0,0]==beam*(B-l)/6 and ff[0,3,0]==beam/6
    # At an equal double pole and s of order 2, the fourth-degree form is
    # the old 27*z²-48*z+128, with z=-2*n*s/(u*v).
    Z=C.gen(2)
    quad=4*C.constant(1)/9+n*Z/3+3*n**2*Z**2/8
    assert 288*quad == 128-48*(-2*n*Z)+27*(-2*n*Z)**2
    # Ordinary finite cancellation B=l gives t/u=-(A-k)/3 at residue.
    assert coefficients(C,rows[0],5)[1,0,0,1,0]==-beam/2
    print("Exact ordinary supports, syzygy coefficient n-bu-av, unequal-pole units and quadratic collision verified.")


if __name__=="__main__":
    main()
