"""Necessary remainder equations at infinity for C walls involving Y3."""
import sympy as sp

x,c,s,b,y,z,a=sp.symbols('x c s b y z a')


def data(C,Y):
    rem=sp.rem(Y,C,x).expand()
    cr=[sp.expand(C).coeff(x,8-j) for j in range(9)]
    yy=[sp.expand(Y).coeff(x,32-j) for j in range(10)]
    cc=[sp.expand(C**3).coeff(x,24-j) for j in range(10)]
    q=[1]
    t=[1]
    for i in range(1,10):
        q.append(sp.expand(yy[i]-sum(cc[k]*q[i-k] for k in range(1,i+1))))
        t.append(sp.expand((q[i]-sum(t[k]*t[i-k] for k in range(1,i)))/2))
    assert not sp.expand(t[5])
    return [rem.coeff(x,i) for i in (7,6,5,3)],(t[6],t[7],sp.expand(t[9]+cr[2]*t[7]+cr[3]*t[6]))


def eliminate(pp):
    gb=sp.groebner(pp,z,b,c,domain=sp.QQ)
    assert [r.as_expr() for r in gb.polys]==[1]


def quintic():
    for d in (0,1):
        (i7,i6,i5,i3),(h6,h5,h3)=data(x**8+b*x**5+d*x**4+c,x**32)
        assert h6==15*b**2/8
        eqs=[i7,i5*h6-i6*h5,i3*h6-i6*h3]
        assert sp.Poly(eqs[0],c).coeff_monomial(c**2)==-10*b**3
        assert sp.Poly(eqs[1],c).coeff_monomial(c**3)==15*b**3/2
        assert all(sp.degree(pp,c)<=deg for pp,deg in zip(eqs,(2,3,3)))
        eliminate([*eqs,z*b-1])
    print("Both quintic heads excluded, including infinite constant.")


def sextic():
    for d in (0,1):
        alpha=a if d else 1
        v=(5*b-y)/2
        C=x**8+alpha*x**6+d*x**4+c+s*(b*x**5+alpha*v*x**3+d*v*x)
        Y=x**32+s*y*x**29
        (i7,i6,i5,i3),(h6,h5,h3)=data(C,Y)
        def lin(pp):
            assert not pp.subs(s,0)
            return sp.factor(pp.diff(s).subs(s,0))
        qs=[lin(pp) for pp in (i7,i5*h6-i6*h5,i3*h6-i6*h3)]
        if not d:
            mat=sp.Matrix(qs).jacobian([b,y])
            assert not any(sp.expand(pp) for pp in mat*sp.Matrix([b,y])-sp.Matrix(qs))
            m1,m2=[sp.Poly(mat[[0,j],:].det(),c) for j in (1,2)]
            assert m1.degree()==m2.degree()==5 and sp.gcd(m1,m2).degree()==0
        else:
            assert sp.expand(lin(h3-s*v*h6)-5*a**3*(-3*b+y)/32)==0
            qs.append(lin(i3-s*v*i6))
            polys=[sp.expand(pp.subs({b:1,y:3})) for pp in qs]
            assert sp.Poly(polys[-1],c).coeff_monomial(c**3)==-3*a
            partial=sp.groebner([*polys[:3],z*a-1],z,a,c,domain=sp.QQ)
            assert [pp.as_expr() for pp in partial.polys]==[
                z-7*a/12,a**2-sp.Rational(12,7),c-sp.Rational(6435,1127)]
            gb=sp.groebner([*polys,z*a-1],z,a,c,domain=sp.QQ)
            assert [r.as_expr() for r in gb.polys]==[1]
    print("Sextic charts: coprime minors, two conormal rows and unit ideal checked.")


if __name__=="__main__":
    quintic()
    sextic()
