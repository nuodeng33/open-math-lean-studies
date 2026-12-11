"""Exact arithmetic replay for the O2 scalar floor transition.
The general minimax, sparse-witness, and approximation proofs are classical.
No floating-point optimization is used by this certificate.
"""
from fractions import Fraction as F
import sympy as S

# Rational phase tests: exact optimal threshold and the residual quadratic.
count = 0
for B in (F(1, 20), F(1, 4), F(1, 2), F(3, 4), F(19, 20)):
    d0 = B / (B + 2)
    d1 = B / 2
    for delta in [d0 * j / 12 for j in range(1, 13)] + [d0 + (d1-d0)*j/12 for j in range(1, 12)]:
        first = delta <= d0
        d = 4*(1+B)*delta/(1+delta)**2 if first else B*B/(B-delta)
        a = B-d
        t = (1+B)*(1-delta)/(1+delta)-1 if first else F(0)
        assert -B < a < B and max(a, 0) <= t < B
        assert (t-a)*(B-t) == delta*d*(1+t)
        assert (B-t)/d > F(1, 2)
        # On the positive threshold interval the comparison gap is
        # T^2 + (delta*d-a-B)T + delta*d+a*B.
        if first:
            assert delta*d-a-B == -2*t and delta*d+a*B == t*t
        else:
            assert delta*d+a*B == 0 and delta*d-a-B >= 0
        # On the negative threshold interval the gap is
        # T^2 - (delta*d+a+B)T + delta*d+a*B, nonnegative for T<=0.
        assert delta*d+a+B > 0 and delta*d+a*B >= 0
        if delta >= d0:
            s = -a
            assert s >= B/(1+B) > B/3
            assert delta == B*s/(B+s)
            assert (1-delta/B) == B/(B+s)
        count += 1
    assert 4*(1+B)*d0/(1+d0)**2 == B*B/(B-d0)
    assert B*B/(B-d1) == 2*B
print('Exact scalar phase and threshold-gap certificates:', count)

# Construct the 31-query estimator from its defining interpolation equations.
p = S.symbols('p'); Q = S.Rational; n = 31
beta = Q(3, 5); r = Q(5, 12); delta = Q(1, 5)
bern = [S.binomial(n,j)*p**j*(1-p)**(n-j) for j in range(n+1)]
U = sum(bern[j]-bern[n-j] for j in range(14))
V = sum(bern[j]-bern[n-j] for j in (14,15))
mat = S.Matrix([[U.subs(p,beta),V.subs(p,beta)],
                [S.diff(U,p).subs(p,beta),S.diff(V,p).subs(p,beta)]])
A,C = mat.inv()*S.Matrix([Q(1,12),Q(5,9)])
assert A == -Q(4820525646209716796875,42304571198113913946132)
assert C == -Q(898125661615337387733161449432373046875,8791231252453230495336293875429188845568)
assert -Q(1,5)<A<C<0 and Q(2,5)<r
f = S.Poly(A*U+C*V,p)
assert S.Poly(f.as_expr()+f.as_expr().subs(p,1-p),p).is_zero
assert f.eval(beta)==Q(1,12) and f.diff().eval(beta)==Q(5,9)
pol,rem = S.div(S.Poly((r-f.as_expr())*p-delta,p),S.Poly((p-Q(2,5))*(p-beta)**2,p))
assert rem.is_zero and pol.degree()==29
h = S.Poly(pol.as_expr().subs(p,Q(2,5)+Q(3,5)*p),p)
k = h.degree()
coeff = [sum(h.nth(j)*S.binomial(i,j)/S.binomial(k,j) for j in range(i+1)) for i in range(k+1)]
assert min(coeff)==Q(45265258125503103035975,42304571198113913946132)>0
print('31-query estimator coefficients:', A, C)
print('Positive Bernstein coefficients of quotient:',len(coeff),'minimum:',min(coeff))
print('Exact finite-query theta-risk certificate:',r/2)
print('ALL EXACT CHECKS PASS')
