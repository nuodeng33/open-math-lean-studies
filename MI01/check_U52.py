"""U52: exact Hermite interpolation, signs and rational margins (SymPy 1.14)."""
import sympy as S

x, t, w, y, u, v = S.symbols("x t w y u v")
a = S.Rational(17, 25)
half = S.Rational(1, 2)
T = 1+t+t**2
R = (x-1)**2 * (x-t)**2
L = lambda z: x**2+z*x+z**2
basis = [x**2, x**3, x**4, S.Integer(1)]

def jet(f):
    return [S.diff(f, x, k).subs(x, z) for z in (1, t) for k in (0, 1)]

inv = S.Matrix([jet(f) for f in basis]).T.inv()

def interpolate(num, den):
    coeff = [S.factor(b) for b in -inv*S.Matrix(jet(num/den))]
    Q = S.cancel((num + den*sum(c*f for c, f in zip(coeff, basis)))/R)
    assert not S.denom(Q).has(x)
    assert S.cancel(num+den*sum(c*f for c, f in zip(coeff, basis))-R*Q) == 0
    return (*coeff, S.Poly(Q, x))

def positive(f):
    # u,v are nonnegative. Require strict positivity also at both zero.
    n, d = S.fraction(S.cancel(f))
    for z in (n, d):
        P = S.Poly(z, u, v, domain=S.QQ)
        assert P.coeff_monomial(1) > 0 and min(P.coeffs()) > 0, P

s = (a+u)/(1+u)
def interval(f):
    positive(S.cancel(f).subs(t, s))

den = L(1)*L(t)
A,B,C,E,Q = interpolate(2*x**3*(w*L(t)+(1-w)*t**3*L(1)), den)
assert S.cancel(B-2*(t-1)*(2*t**2+3*t+2)*((1+t**2)*w-t**2)/(3*T**2)) == 0
assert Q.degree() == 4
for wi in (0, t**2/(1+t**2), half):
    interval(-A.subs(w, wi))
    for i in range(5):
        margin = 0 if wi == 0 else S.Poly(den, x).nth(i)/24
        interval(Q.nth(i).subs(w, wi)-margin)
print("base: A<0; Q>0 coefficientwise; Q>den/24 on upper angular half")

Ax,Bx,Cx,Ex,Qx = interpolate(x, 1)
assert S.cancel(Bx-1/t) == 0 and S.cancel(Qx.as_expr()+1/(2*t*(1+t))) == 0
interval(-Ax)
Ay,By,Cy,Ey,Qy = interpolate(x**3, L(y))
assert Qy.degree() == 2
for f in [-Ay, *Qy.all_coeffs()]:
    positive(f.subs(y, t+v).subs(t, a+u))
N = (3*t**2*y**2+2*t**2*y+t**2+2*t*y**3+5*t*y**2+
     2*t*y+y**4+2*y**3+3*y**2)
assert S.cancel(By-(t-y**2)*N/((t**2+t*y+y**2)**2*(y**2+y+1)**2)) == 0
T0 = 1+a+a**2
assert (1-a)*21/(3*a**2*T0)**2 < 1
assert (1-a**3)**2/(4*a**2) < S.Rational(1, 3)
assert 7*(1-a)**2/(4*T0**2) < S.Rational(1, 24)
print("linear and resolvent corrections: exact jets, positive coefficients, margins PASS")
