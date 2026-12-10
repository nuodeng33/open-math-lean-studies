"""Exact checks for the equilateral cap value and the scaled planar switch."""
from math import comb

import sympy as sp


def check_first_cap():
    q, a, b, z, x, y = sp.symbols("q a b z x y")
    h = a / 2
    S = 1 - q
    correction = sp.integrate(x**2 - (x - a*x - z)**2, (x, 0, -z/a))
    assert sp.cancel(correction - (a+1)*z**3/(3*a**2)) == 0

    def moment(k):
        return 1 if k == 0 else q / (k + 1)

    def sum_moment(k):
        return sum(comb(k, j)*moment(j)*moment(k-j) for j in range(k+1))

    def intercept_moment(k):
        return sum(comb(k, j)*b**(k-j)*(-h)**j*sum_moment(j) for j in range(k+1))

    def positive_moment(k):
        one_partner = b**(k+1)/(h*(k+1))
        two_partners = b**(k+2)/(h**2*(k+1)*(k+2))
        assert sp.cancel(sp.integrate((b-h*x)**k, (x, 0, b/h)) - one_partner) == 0
        assert sp.cancel(sp.integrate(sp.integrate((b-h*(x+y))**k, (y, 0, b/h-x)),
                                      (x, 0, b/h)) - two_partners) == 0
        return S**2*b**k + 2*q*S*one_partner + q**2*two_partners

    risk = S*positive_moment(2) + q*(
        (a-1)**2/3 + (a-1)*intercept_moment(1) + intercept_moment(2)
        + (a+1)*(intercept_moment(3)-positive_moment(3))/(3*a**2)
    )
    fa, fb = sp.cancel(sp.diff(risk, a)/q), sp.diff(risk, b)
    origin = {q: 0, a: 1, b: 0}
    equations = sp.Matrix([fa, fb])
    jac = equations.jacobian([a, b]).subs(origin)
    assert equations.subs(origin) == sp.zeros(2, 1)
    assert jac == sp.Matrix([[sp.Rational(2, 3), 1], [0, 2]])
    first = -jac.inv()*equations.diff(q).subs(origin)
    assert first == sp.Matrix([sp.Rational(11, 32), 0])
    a2, b3 = sp.symbols("a2 b3")
    a_branch = 1 + q*first[0] + q**2*a2
    assert sp.series(fb.subs({a: a_branch, b: 0}), q, 0, 3).removeO() == -31*q**2/96
    b_branch = sp.Rational(31, 192)*q**2 + q**3*b3
    assert sp.series(fb.subs({a: a_branch, b: b_branch}), q, 0, 3).removeO() == 0
    polynomial = sp.series(3*risk.subs({a: a_branch, b: b_branch}), q, 0, 4).removeO()
    assert sp.expand(polynomial) == 3*q**2/8 + 7*q**3/1024


def check_limiting_switch():
    t = sp.symbols("t")
    h = lambda v: (2*v**2-v**3)/3
    envelope = sp.expand(h(1-2*t**2) + 2*h(t))
    assert sp.factor(envelope - sp.Rational(3, 8)) == (
        (2*t-1)**2 * (16*t**4+16*t**3+4*t**2-4*t-1) / 24
    )
    assert sp.factor(sp.diff(envelope, t)) == (
        2*t*(2*t-1)*(12*t**3+6*t**2-t-2)/3
    )


if __name__ == "__main__":
    check_first_cap()
    check_limiting_switch()
    print("O4: first-cap moments, stationary coefficients, and limiting switch verified exactly.")
