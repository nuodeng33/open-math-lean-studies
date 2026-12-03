"""A small homogeneous Nullstellensatz degree for both critical models."""
import sympy as S
from superquartic_balanced import rows
from superquartic_critical import residues


def main():
    U,V,T,K,L,c,z = S.symbols("U V T K L c z")
    angular=rows(False)
    for sextic,head,eta in ((True,K,L),(False,L,K)):
        def expression(poly):
            return sum(S.Rational(int(x.numerator),int(x.denominator))*U**idx[2]*V**idx[3]*T**idx[4]
                       for idx,x in poly.to_dict().items())
        f=[a.subs(head,0)+c*expression(b) for a,b in zip(angular[:5],residues(sextic)[:5])]
        assert S.expand(f[0]).coeff(V)==-S.Rational(4,3)
        v0=S.expand(f[0].subs(V,0)*3/4)
        polys=[S.Poly(h.subs(V,v0),U,T,eta,c,domain=S.QQ) for h in f[1:]]
        assert [p.total_degree() for p in polys]==([3,3,4,4] if sextic else [3,4,3,4])
        polys.append(S.Poly(eta*T,U,T,eta,c,domain=S.QQ))
        generators=[f.homogenize(z).as_expr() for f in polys]
        basis=S.groebner(generators,U,T,eta,c,z,order="grevlex",domain=S.QQ)
        assert basis.reduce(z**7)[1]!=0 and basis.reduce(z**8)[1]==0
        print("sextic" if sextic else "quintic", "exact nilpotence exponent = 8")


if __name__=="__main__":
    main()
