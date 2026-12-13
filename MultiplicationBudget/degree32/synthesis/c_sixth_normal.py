"""C vertical Y6. Reduction to two strict axes."""
from c_fifth_escape import *
from c_mixed_vertical import i6,i5,i3,coef
u=sp.Symbol('u')

def initial(f):
    # a,b,d,u,v denote physical coefficients (v is not the ratio).
    result=0
    for mm,cf in f.to_dict().items():
        if any(mm[6:]):
            continue
        i,j,k,p,l,r=mm[:6]
        assert p>=l
        result+=sp.Rational(str(cf))*a**i*b**j*d**k*u**(p-l)*v**l*s**r
    return sp.expand(result)


def finite_normal():
    m,z,aux=sp.symbols("m z aux")
    a0=sp.Rational(2,5)
    eqs=[m*b+z*b+a0,m*u+d*z+b,m*v+z*b+d,u+z*v,
         m*u*v+z*(d*v+b*u)+d*u+b*v]
    eqs.extend([initial(t6)+z*initial(t5)+m*initial(t3),initial(r11),b*aux-1])
    assert list(sp.groebner([sp.expand(f.subs(a,a0)) for f in eqs],
                            aux,m,z,u,v,d,b,domain=sp.QQ,order="grevlex"))==[1]
    vals=[initial(ff).subs({a:0,b:0,u:0,v:1}) for ff in (qs[0],t5,t3,i3)]
    verify(vals,[4*d,-sp.Rational(3,2),0,2*(-3*d**2+2*s)])
    print("Finite normal unit ideal and normalized linear head confirmed.")


def large_linear():
    # In the large-linear argument of c_fifth_escape, the condition
    # r*v -> 0 can be removed, even if t^3*v is only bounded.
    # Verify divisibility on every top constant coefficient.
    rows=[*qs[:3], P,Q,Q2,g,h]
    for f in rows:
        top=coef(f,5,f.degrees()[5])
        assert top.degrees()[4]<=1
        val=top.derivative(4)
        assert not val.compose(*[T/4 if i==0 else gen for i,gen in enumerate(A.context().gens())])
    verify([initial(qs[0]).subs({a:0,b:0,d:0,u:1})],[4*v])
    # At lower constant degree check also when t^3*v is itself a unit.
    for f,e,par in [(qs[0],2,0),(qs[1],3,0),(qs[2],3,-18),(P,2,9),(Q,1,3)]:
        ff=initial(coef(f,5,e-1)).subs({a:0,b:0,d:0,u:1})
        verify([ff],[par*v])
    for f,e,val in [(J2,0,-sp.Rational(5,4)),(J1,0,-5*v/4),
                    (n2,1,-sp.Rational(3,4)),(n1,1,-3*v/4),
                    (t6,0,-sp.Rational(3,2)),(r11,0,3*v/2),
                    (jred,1,0),(ps1[0],0,0)]:
        verify([initial(coef(f,5,e)).subs({a:0,b:0,d:0,u:1})],[val])
    verify([initial(coef(ps0[0],5,1)).subs({a:0,b:0,d:0,u:1})],[0])
    print("Large linear perturbation extended through the physical endpoint.")


if __name__=="__main__":
    finite_normal()
    large_linear()
