"""Exact checks of U10 (3,5) only, not an existence test for global extrema."""
from sympy import I, Matrix, Rational as F, diag, sqrt, symbols, simplify, zeros

# p=5/2: choose singular values 16,1 and equal 9,9, so W^(1/4)
# and both divided differences are rational. Strip g*c^(2-p).
P = Matrix([[1+I, 2-I], [1, 1+2*I]])
D = diag(2,3)
for h,l,a,b in [(16,1,F(1,85),F(84,85)),
                (9,9,F(1,108),F(9,4))]:
    T = diag(h,l)
    U = (D.inv()*P.inv()*T).H
    M,N = (P.H*P).expand(),(U.H*U).expand()
    ell,tau = a*(h*h+l*l)+b,a*h*l
    assert (P*D*U.H-T).applyfunc(simplify)==zeros(2)
    for V,F1,F2 in [(P,M,N),(U,N,M)]:
        H = (V.H*diag(sqrt(h),sqrt(l))*V).expand()
        assert (H-ell*F1+a*F1.det()*(D*F2*D).adjugate()).applyfunc(simplify)==zeros(2)
        m,n = F1[0,1]/sqrt(F1.det()), F2[0,1]/sqrt(F2.det())
        assert simplify(H[0,1]/sqrt(F1.det())-ell*m-tau*n)==0

a,b,c,d,A,B,C,D,m,h,n,k = symbols("a b c d A B C D m h n k")
R = Matrix([[b-a,0,-A,-B],[0,c-d,-C,-D],[-A,-C,c-a,0],[-B,-D,0,b-d]])
v = Matrix([m,-h,n,-k])
e = Matrix([b*m+B*k-a*m-A*n,d*h+D*k-c*h-C*n,
            c*n+C*h-a*n-A*m,d*k+D*h-b*k-B*m])
assert (R*v-e).expand()==zeros(4,1)
assert R.extract([0,2],[1,2]).det()== -A*C
print("U10: 2x2 Cayley-Hamilton, both off-diagonals, repeated node, resonance signs OK")

