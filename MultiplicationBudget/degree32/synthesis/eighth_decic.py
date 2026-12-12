"""Bounded D, unbounded first or second direction in the third reflection."""
from sympy import symbols, Poly, expand, cancel, div

q,r,a,b,c,V,U,W,Z,m=symbols('q r a b c V U W Z m')
S=3*r**2-2*a*r+b
B0=b-r*(a-r)
beta=c-r*B0
S0=q**2+(a-r)*q+B0
I=V*q**3+U*q**2+W*q+Z
x=V-2*m

def rows():
    F=r*S+2*beta
    f=m*r*S+I.subs(q,-r)-beta*x
    # F,f are the constants of D1,D2 multiplied by S.
    Q1=div(-(q*S+F)*S0,q+r,q)[0]
    Q2=div(I*S-(m*q*S+f)*S0,q+r,q)[0]
    T=expand((q*S+F)*Q2+(m*q*S+f)*Q1+S**2*(q*S0*x+beta*(2*m-4*x)))
    # Direct monic remainder works at r=0, with no division by r.
    rem=expand(div(T,q*(q+r),q)[1])
    return rem.coeff(q,0),rem.coeff(q,1)


def main():
    p0,p2=rows()
    assert all(Poly(P,m,V,U,W,Z).total_degree()==1 for P in (p0,p2))
    a0,a2=p0.diff(m),p2.diff(m)
    hit=cancel((a0*p2-a2*p0)/S)
    H=Poly(hit,r,a,b,c,V,U,W,Z)
    assert H.degree(r)==10 and H.total_degree()>=10
    assert expand(hit.coeff(r,10)-(282*a*V-376*U))==0
    assert hit==expand(sum(L*hit.diff(L) for L in (U,V,W,Z)))
    assert [Poly(P,r).degree() for P in (a0,a2,hit.diff(U),hit.diff(W))]==[7,6,10,9]
    def mod(f):
        return Poly(f.subs({a:17,b:74,c:99}),r,modulus=101)
    a0p,a2p,up,wp=map(mod,(a0,a2,hit.diff(U),hit.diff(W)))
    assert [p.degree() for p in (a0p,a2p,up,wp)]==[7,6,10,9]
    assert a0p.gcd(a2p).degree()==up.gcd(wp).degree()==0
    print("First pole: coprime slopes, primitive linear eliminant of r-degree 10.")

    # If only direction two escapes, normalize to m=1, x=-2.
    u,v,h=symbols("u v h")
    N=h+r**2*u-r*v
    cond=-2*N*S**2-2*beta*((v-2*u*r)*S-2*N*(a-3*r))
    res=expand(cond.subs(h,(b*u-(2*a*u-3*v)*r)/3))
    assert expand(res.diff(c)-2*S*(2*a*u-3*v)/3)==0
    print("Second pole only: H=0 would force a nontrivial relation on the free target c.")


if __name__=='__main__':
    main()
