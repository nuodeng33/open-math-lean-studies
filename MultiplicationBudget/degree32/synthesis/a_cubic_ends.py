"""Cubic target escape of A. Signed endpoint formula and exact sample counts."""
import sympy as sp
from a_linear_head import G1,u
from a_ray_index import limit_rows, AA, symbols, homogen, signed, series, zero, l


def count(P,Q,D,B):
    assert [pp.derivative(22) for pp in G1[:7]]==[0,0,0,0,0,0,2*u]
    assert B.derivative(10)==2 and not Q.derivative(10)
    assert Q.derivative(12)==1 and not P.derivative(12)
    assert not Q.derivative(11)
    ph,qh,dh,bh=[homogen(m,k) for m,k in ((P,10),(Q,11),(D,12),(B,13))]
    f,g,d,b=[sp.Poly(symbols(h[0]),AA,domain=sp.QQ) for h in (ph,qh,dh,bh)]
    assert (f.degree(),g.degree(),d.degree(),b.degree())==(5,5,6,6)
    assert (11*g+2*d).rem(f).is_zero
    assert sp.gcd(f,g).as_expr()==sp.gcd(f,b).as_expr()==AA
    for x,y,den,s in [(-9,-8,1,1),(-9,-8,10,-1),(-11,-10,50,1),(-5,-4,100,-1)]:
        a0,a1=sp.Rational(x,den),sp.Rational(y,den)
        assert f.eval(a0)*s<0<s*f.eval(a1)
        for pp,sgn in [(b,s),(g,-s),(d,s)]:
            assert sgn*pp.eval(a0)>0 and pp.count_roots(a0,a1)==0
    ax=[zero]*10
    for i in range(1,10):
        ax[i]=-series(ph,ax)[i]/8
    h=series(dh,ax)[9]
    assert h.derivative(14)==-4
    assert series(qh,ax)==[zero]*9+[-h/4]
    assert series(bh,ax)==[zero]*9+[9*h/2]
    print("Cubic direction coefficient 2U, 56 and 46 intersections, four simple signs verified.")


def determinant():
    a,b,c,d,f,g,m,q,s=sp.symbols("a b c d f g m q s")
    mat=sp.Matrix([[a,b,0],[c,d,-4*s*m*q],[f,g,0]])
    assert sp.expand(mat.det()-4*s*m*q*(a*g-b*f))==0


def samples(P,Q,D,B):
    for tags,expected in [([j*j-4*j+5 for j in range(15)],(4,4,-5,-2,4,2)),
                          ([0,0,0,0,-1,-1,-4,1,-3,-1,-4,3,0,-2,-2],(3,3,5,2,-3,-1))]:
        L=signed(tags,P,D,B,Q,51)[3]
        M=signed(tags,P,Q,B,D,46)[3]
        u,v,deg,sg=signed(tags,P,B,Q*D,Q,56)
        ds=signed(tags,P,B,D,Q,56)[3]
        qs=signed(tags,P,B,Q,D,56)[3]
        assert deg==4 and ds==1-L and qs==-M and (ds+qs)%2==0
        got=(u,v,L,M,(ds+qs)//2,(ds-qs)//2)
        print("Real points by end, L, M, two index contributions:",got)
        assert got==expected


if __name__=="__main__":
    rows=limit_rows()
    count(*rows)
    determinant()
    samples(*rows)
