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


def check_fixed_q_endpoint():
    q, a, b, k, y = sp.symbols("q a b k y")
    S = 1 - q
    z = b - k*y
    affine_risk = (a-1)**2/3 + (a-1)*z + z**2
    square_risk = (
        sp.integrate(affine_risk, (y, 0, 1))
        + sp.integrate((a+1)*z**3/(3*a**2), (y, b/k, 1))
    )
    # Analytic chamber 0 < b < k and b-k > -a, with k=-g.
    row = S**2*b**2 + S*q*b**3/(3*k) + S*q*affine_risk.subs(y, 0) + q**2*square_risk
    a1, a2, b2, b3 = sp.symbols("a1 a2 b2 b3")
    length = 1 + a1*q + a2*q**2
    bias = b2*q**2 + b3*q**3
    balanced = {a: length, k: length, b: bias}
    assert sp.limit(sp.diff(row, b, 2).subs(balanced), q, 0) == 2
    assert sp.limit(sp.diff(row, b, 3).subs(balanced)/q, q, 0) == 2
    assert sp.limit(-sp.diff(row, k).subs(balanced)/q**2, q, 0) == -sp.Rational(1, 6)
    centered_third_moment = q/4 - 3*(q/2)*(q/3) + 2*(q/2)**3
    assert sp.factor(centered_third_moment) == q*(q-1)**2/4

    xi = sp.symbols("xi")
    C = S*q/3 + q**2/8 + (S*q/2+q**2/3)*xi + q**2*(xi**2/4-xi**3/6+xi**4/24)
    H = q/3-q**2/4 + 2*(S*q/2+q**2/6)*xi + (S**2+S*q+q**2/2)*xi**2 + q*xi**3/3-q**2*xi**4/12
    K = 2*sp.diff(C, xi)*H - C*sp.diff(H, xi)
    assert sp.limit(K/q, q, 0) == -2*xi/3
    assert sp.factor(K.subs(xi, 0)) == -q**3*(4*q-5)/72

    variance_cubic = 2 * sp.Rational(1, 3) * sp.Rational(3, 4) * sp.Rational(1, 2) / 2
    third_cubic = 2 * sp.Rational(1, 4) * (-sp.Rational(1, 4)) / 6
    clipping_cubic = 2*sp.Rational(2, 3)*sp.integrate((-y/2)**3, (y, 0, 1))
    assert variance_cubic == sp.Rational(1, 8)
    assert third_cubic == -sp.Rational(1, 48)
    assert clipping_cubic == -sp.Rational(1, 24)
    total = variance_cubic + third_cubic + clipping_cubic
    assert total == sp.Rational(1, 16)
    assert 2*sp.sqrt(2)*total == sp.sqrt(2)/8


def check_near_one_moments():
    b, h1, h2, x, y = sp.symbols("b h1 h2 x y")
    for degree in (2, 3):
        solo = sp.integrate((b-h1*x)**degree, (x, 0, b/h1))
        joint = sp.integrate(sp.integrate((b-h1*x-h2*y)**degree,
                                          (y, 0, (b-h1*x)/h2)), (x, 0, b/h1))
        assert sp.cancel(solo - b**(degree+1)/(h1*(degree+1))) == 0
        assert sp.cancel(joint - b**(degree+2)/(h1*h2*(degree+1)*(degree+2))) == 0


def check_uniform_endpoint_signs():
    y = sp.symbols("y")
    strong_derivative = -4*sp.integrate(y**2*(1-y), (y, 0, 1))
    weak_curvature = 4*sp.integrate(y**2, (y, 0, 1))
    angular = weak_curvature*sp.eye(2) + strong_derivative*sp.ones(2)
    assert angular - sp.Rational(2,3)*sp.eye(2) == sp.Matrix([[1,-1],[-1,1]])/3

    # Uniform centered-tail lower bound for one or two sparse partners.
    q_max, window = sp.Rational(1,100), sp.Rational(9,10)
    for partners in (1, 2):
        mean_max = partners*q_max/2
        weight = partners*(1-q_max)**(partners-1)
        one_active = weight*(1-window-mean_max)**3/3
        small_shift = weight*(1-2*mean_max)**3/3 - mean_max**2/q_max
        assert min(one_active, small_shift) > sp.Rational(1,5000)

    one_active_bias = sp.integrate(y-window, (y, window, 1))
    assert 4*one_active_bias - window/2 == -sp.Rational(43,100)


def check_single_edge_reflection():
    q, s = sp.symbols("q s")
    S, r = 1-q, q/2-s
    inner = S**2*(q*S/3+q*r-r**2)
    direct = q*((S+r)**3-r**3)/3-S*r**2
    assert sp.expand(inner-direct) == 0
    assert sp.expand(sp.diff(inner,s)+2*S**2*s) == 0
    outer = q*(1-q/2-s)**3/3
    assert sp.expand((inner-outer).subs(s,q/2)) == 0


def check_simplex_angle_curvature():
    theta = sp.symbols("theta")
    h = -sp.cos(theta)
    contribution = (2*h**2-h**3)/3
    assert sp.diff(contribution, theta, 2).subs(theta, 2*sp.pi/3) == sp.Rational(1, 24)


def check_finite_q_switch_displacement():
    t = sp.symbols("t")
    w = 1 - 2*t**2
    h = lambda d: (2*d**2-d**3)/3
    length_derivative = lambda d: -d/2 + 2*d**2/3 - d**3/4

    def triple_row(x, y, upper_triangle=False):
        result = (x*x+y*y)/3 + x*y/2 - (x**3+y**3)/6 - (x*x*y+x*y*y)/3
        if upper_triangle:
            tail = x+y-1
            result += tail**4/(12*x*y) + tail**5/(30*x*y)
        return result

    half = sp.Rational(1, 2)
    equilateral_cubic = (
        3*triple_row(half, half)-3*h(half)-sp.Rational(9, 4)*(2*length_derivative(half))**2
    )
    assert equilateral_cubic == sp.Rational(7, 1024)
    leading = h(w)+2*h(t)
    high_cubic = (
        2*triple_row(w, t, True) + triple_row(t, t) - leading
        - sp.Rational(3, 4)*(2*(length_derivative(w)+length_derivative(t))**2
                             + (2*length_derivative(t))**2)
    )
    slope = sp.cancel((equilateral_cubic - high_cubic) / (sp.diff(leading, t)/sp.diff(w, t)))
    lo, hi = sp.Rational(4416017, 10**7), sp.Rational(4416018, 10**7)
    threshold = sp.Poly(16*t**4+16*t**3+4*t**2-4*t-1, t)
    assert threshold.eval(lo) < 0 < threshold.eval(hi)
    assert threshold.count_roots(lo, hi) == 1
    for positive in (slope + sp.Rational(146, 1000), -sp.Rational(145, 1000) - slope):
        numerator, denominator = sp.fraction(sp.cancel(positive))
        assert sp.Poly(numerator, t).count_roots(lo, hi) == 0
        assert sp.Poly(denominator, t).count_roots(lo, hi) == 0
        assert positive.subs(t, (lo+hi)/2) > 0


if __name__ == "__main__":
    check_first_cap()
    check_limiting_switch()
    check_fixed_q_endpoint()
    check_near_one_moments()
    check_uniform_endpoint_signs()
    check_single_edge_reflection()
    check_simplex_angle_curvature()
    check_finite_q_switch_displacement()
    print("O4: cap and endpoint moments, uniform endpoint signs, and shape switch checked exactly.")
