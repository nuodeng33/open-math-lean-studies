"""Exact integrated-Hessian certificate for the weighted q=0.625 anchor."""

from collections import defaultdict
from fractions import Fraction
from itertools import product

import sympy as sp
from sympy.polys.domains import QQ
from sympy.polys.rings import ring

from verify_four_line_local_switch import Interval, ldlt


ACTIVATION = (Fraction("0.62499"), Fraction("0.62501"))
BIAS_ROOT = (Fraction("0.32330"), Fraction("0.32336"))
COMPENSATION = Fraction(33, 4000)
MEAN_PENALTY = Fraction(29, 50)
SHAPE_BOX = (
    (Fraction(-3, 250), Fraction(3, 250)),
    (Fraction(-3, 200), Fraction(1, 50)),
    (Fraction(-1, 500), Fraction(1, 500)),
)


def positive_on_interval(expr, variable, endpoints):
    """Certify positivity by a rational half-line polynomial substitution."""
    lo, hi = map(sp.Rational, endpoints)
    poly = sp.Poly(expr, variable)
    z = sp.Dummy("z")
    transformed = sp.Poly(
        sum(c * (lo + hi*z)**i * (1 + z)**(poly.degree() - i)
            for (i,), c in poly.terms()),
        z,
    )
    return (all(c >= 0 for c in transformed.all_coeffs())
            and transformed.eval(0) > 0 and poly.eval(hi) > 0)


def verify_weighted_integrated_local(H, C, variables):
    """Verify and return the exact local shape box for the lower row chamber."""
    U, V, B, q = variables
    R, x, y, t, qshift, bshift = ring("x,y,t,qshift,bshift", QQ)
    half = QQ(1, 2)
    qcenter = sum(ACTIVATION) / 2
    bcenter = sum(BIAS_ROOT) / 2
    bstar = QQ.convert(bcenter) + bshift
    activation = QQ.convert(qcenter) + qshift
    equations = (half + x + y, half - x + y, bstar + y + t, activation)
    reference = (half, half, bstar, activation)

    def substitute(expr, arguments):
        poly = sp.Poly(sp.cancel(expr), *variables)
        powers = [[a**i for i in range(poly.degree(v)+1)]
                  for a, v in zip(arguments, variables, strict=True)]
        result = R.zero
        for indices, coefficient in poly.terms():
            term = R.ground_new(QQ.convert(coefficient))
            for axis, power in enumerate(indices):
                term *= powers[axis][power]
            result += term
        return result

    # The score has the lower-hinge formula throughout this box.
    x_max, y_max, t_max = (max(map(abs, endpoints)) for endpoints in SHAPE_BOX)
    assert BIAS_ROOT[0] > y_max + t_max
    assert BIAS_ROOT[1] + x_max + t_max < Fraction(1, 2)
    assert x_max + y_max < Fraction(1, 2)
    at_equilateral = {U: sp.Rational(1, 2), V: sp.Rational(1, 2)}
    H0, C0 = H.subs(at_equilateral), C.subs(at_equilateral)
    stationary = 2*C0.diff(B)*H0 - C0*H0.diff(B)
    assert positive_on_interval(stationary.subs(B, sp.Rational(BIAS_ROOT[0])), q, ACTIVATION)
    assert positive_on_interval(-stationary.subs(B, sp.Rational(BIAS_ROOT[1])), q, ACTIVATION)

    h_expr, c_expr = sp.cancel(U*V*H), sp.cancel(U*V*C)
    h, c = substitute(h_expr, equations), substitute(c_expr, equations)
    Hstar, Cstar = 4*substitute(h_expr, reference), 4*substitute(c_expr, reference)
    Hu = 4*substitute(sp.diff(h_expr, U), reference) - 2*Hstar
    Cu = 4*substitute(sp.diff(c_expr, U), reference) - 2*Cstar
    A_num = Cstar**2 * Hstar
    K_num = -QQ(9, 4)*(2*Cstar*Cu*Hstar - Cstar**2*Hu)
    u, v = equations[:2]
    d = 1 + u**2 + v**2
    shape = QQ(9, 4)*(u-v)**2 - QQ.convert(MEAN_PENALTY)*d**2*(u+v-1)**2
    target_num = (A_num*d**4 + K_num*(d**3 - QQ(2, 3)*d**4)
                  + QQ.convert(COMPENSATION)*Hstar**2*shape)
    gap = target_num*u*v*h - d**4*Hstar**2*c**2

    # The constant term is identically zero. Linear terms vanish at the bias root.
    root_polynomial = substitute(stationary, reference)
    linear = defaultdict(lambda: R.zero)
    for (i,j,k,m,n), coefficient in gap.items():
        if i+j+k <= 1:
            linear[i,j,k] += coefficient*qshift**m*bshift**n
    assert linear[0,0,0] == R.zero
    for e in ((1,0,0), (0,1,0), (0,0,1)):
        assert linear[e].div(root_polynomial)[1] == R.zero

    q_box = Interval(ACTIVATION[0]-qcenter, ACTIVATION[1]-qcenter)
    b_box = Interval(BIAS_ROOT[0]-bcenter, BIAS_ROOT[1]-bcenter)
    qp = [q_box**i for i in range(gap.degree(qshift)+1)]
    bp = [b_box**i for i in range(gap.degree(bshift)+1)]
    coefficients = defaultdict(lambda: Interval.point(0))
    for (i,j,k,m,n), coefficient in gap.items():
        if i+j+k >= 2:
            coefficients[i,j,k] += Fraction(int(coefficient.numerator),
                                             int(coefficient.denominator))*qp[m]*bp[n]

    # For each homogeneous term P_d, Euler's identity gives
    # P_d(s) = s^T Hess(P_d)(s) s / (d(d-1)).
    powers = [[Interval(*span)**i for i in range(max(e[axis] for e in coefficients)+1)]
              for axis, span in enumerate(SHAPE_BOX)]
    matrix = [[Interval.point(0) for _ in range(3)] for _ in range(3)]
    for exponents, coefficient in coefficients.items():
        degree = sum(exponents)
        for i,j in product(range(3), repeat=2):
            scale = exponents[i]*(exponents[j]-int(i==j))
            if scale <= 0:
                continue
            term = coefficient*Fraction(scale, degree*(degree-1))
            for k in range(3):
                term *= powers[k][exponents[k]-int(i==k)-int(j==k)]
            matrix[i][j] += term
    ldlt(matrix)
    return [[float(a),float(b)] for a,b in SHAPE_BOX]
