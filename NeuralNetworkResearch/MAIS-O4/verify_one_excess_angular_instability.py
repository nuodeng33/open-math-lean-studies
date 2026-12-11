"""Exact collinear exclusion at activation 14/25 for one excess feature."""

from fractions import Fraction as Q

import sympy as sp

from verify_four_line_cap import bernstein_lower_bound
from verify_four_line_local_switch import Interval, interval_evaluator

ACTIVATION = Q(14, 25)
SPARSITY = 1 - ACTIVATION
VARIANCE = ACTIVATION / 3 - ACTIVATION**2 / 4
BIAS_BRACKET = Q(18896793555, 10**11), Q(18896793557, 10**11)
LOCAL_BIAS = Q(17, 100), Q(21, 100)
LOCAL_RATIO = Q(19, 20)
GAIN_FLOOR = Q(141197057100, 10**12)
SLOPE = Q(1156537202, 10**10)
r, b, w = sp.symbols("r b w")
gain, slope, shift = sp.symbols("gain slope shift")


def moments(own, off, bias, reflected, upper_active, activation=ACTIVATION):
    """Return square and mixed moments for 0 <= bias <= off."""
    q, S = activation, 1-activation

    def conditional(z, upper):
        return (
            S*z**2 + q*(upper**3-z**3)/(3*own),
            q*(upper**2/(2*own) + (z**3-upper**3)/(6*own**2)),
        )

    def primitive(z, upper):
        return (
            S*z**3/3 + q*(upper**4-z**4)/(12*own),
            q*(upper**3/(6*own) + (z**4-upper**4)/(24*own**2)),
        )

    top = own + bias
    bottom = own + bias - off if upper_active else 0
    atom = conditional(0, bottom) if reflected else conditional(bias, top)
    high, low = primitive(bias, top), primitive(0, bottom)
    return tuple(sp.cancel(S*c + q*(u-l)/off) for c, u, l in zip(atom, high, low))


def check_local_comparison():
    H, C = moments(sp.Integer(1), r, b, False, True)
    stationary = sp.cancel(2*C.diff(b)*H-C*H.diff(b)).subs(r, 1)
    lo, hi = BIAS_BRACKET
    assert stationary.subs(b, lo) > 0 > stationary.subs(b, hi)
    evaluate = interval_evaluator({b: Interval(lo, hi)})
    F = C**2 / H
    A = evaluate(sp.cancel(F.subs(r, 1)))
    K = evaluate(sp.cancel(-2*F.diff(r).subs(r, 1)))
    scale = evaluate(sp.cancel((C/H).subs(r, 1)))
    assert GAIN_FLOOR < A.lo
    p = 1 / (1 + r*r)
    margin = sp.cancel(r*r*(1+r*r)*((gain+slope*(p-sp.Rational(1, 2)))*H-C*C))
    hessian = sp.hessian(margin, (r, b))
    ratio_box = LOCAL_RATIO, 1/LOCAL_RATIO
    bias_mid = sum(LOCAL_BIAS) / 2
    evaluate_local = interval_evaluator({
        r: Interval(ratio_box[0]-1, ratio_box[1]-1),
        b: Interval(LOCAL_BIAS[0]-bias_mid, LOCAL_BIAS[1]-bias_mid),
        gain: A,
        slope: K,
    })
    d0, cross, d1 = (
        evaluate_local(sp.Poly(hessian[i, j].subs({r: r+1, b: b+bias_mid}), r, b).as_expr())
        for i, j in ((0, 0), (0, 1), (1, 1))
    )
    assert d0.lo > 0 and (d0*d1 - cross**2).lo > 0
    return K, scale


def bias_chambers(weak, reflected, near_equal):
    lo, hi = LOCAL_BIAS
    if weak:
        own, off = r, sp.Integer(1)
        if near_equal and not reflected:
            partitions = ((0, 1-r, False), (1-r, lo*r, True), (hi*r, 1, True))
        else:
            partitions = ((0, 1-r, False), (1-r, 1, True))
    else:
        own, off = sp.Integer(1), r
        partitions = ((0, lo, True), (hi, r, True)) if near_equal and not reflected else ((0, r, True),)
    for start, end, upper_active in partitions:
        yield moments(own, off, start + (end-start)*w, reflected, upper_active)


def cleared_polynomial(expression):
    numerator, denominator = sp.fraction(sp.cancel(expression))
    assert all(c > 0 for c in sp.Poly(denominator, r, w).coeffs())
    terms = sp.Poly(numerator, r, w).terms()
    order = min(i for (i, _), _ in terms)
    return sp.Poly.from_dict({(i-order, j): c for (i, j), c in terms}, (r, w))


def row_comparisons(weak, near_equal):
    p = (r*r if weak else 1) / (1 + r*r)
    target = GAIN_FLOOR + SLOPE * (p - sp.Rational(1, 2)) + shift
    comparisons = [target - ACTIVATION**2/4 - VARIANCE*p]
    for reflected in (False, True):
        comparisons.extend(target*H-C*C for H, C in bias_chambers(weak, reflected, near_equal))
    return [cleared_polynomial(expr) for expr in comparisons]


def check_covers(polynomials, ratio_span, shift_value):
    checked = 0
    for polynomial in polynomials:
        fixed = sp.Poly(polynomial.as_expr().subs(shift, shift_value), r, w)
        pending = [(Q(0), Q(1), 0)]
        while pending:
            lo, hi, depth = pending.pop()
            checked += 1
            if bernstein_lower_bound(fixed, (r, w), (ratio_span, (lo, hi))) >= 0:
                continue
            assert depth < 8, (ratio_span, shift_value, lo, hi)
            mid = (lo + hi)/2
            pending.extend(((lo, mid, depth+1), (mid, hi, depth+1)))
    return checked


def check_exterior(K):
    # Each transfer from the stronger row is matched by the opposite transfer
    # to the weaker row. Endpoints share denominator 640.
    endpoints = (0, 152, 228, 266, 304, 323, 342, 361, 380, 399, 418, 456, 494, 532, 608)
    transfers = (
        -75715507, -71028774, -58688449, -48833676, -41182067, -36128881, -31207976,
        -26490290, -22038201, -17905728, -12404916, -6557722, -2593971, -265873,
    )
    assert endpoints[-1] == 640*LOCAL_RATIO and len(transfers) == len(endpoints)-1
    strong, weak = (row_comparisons(side, False) for side in (False, True))
    count = 0
    for (lo, hi), proposal in zip(zip(endpoints, endpoints[1:]), transfers):
        span = Q(lo, 640), Q(hi, 640)
        allowance = Q(proposal, 10**10)
        count += check_covers(strong, span, allowance)
        count += check_covers(weak, span, -allowance-Q(1, 10**8))

    # The slope error times |p-1/2| is bounded by half the error.
    error = max(abs(K.lo-SLOPE), abs(K.hi-SLOPE))/2
    near_count = sum(check_covers(row_comparisons(side, True), (LOCAL_RATIO, Q(1)), -error)
                     for side in (False, True))
    return count, near_count


def check_instability(a):
    q, S = ACTIVATION, SPARSITY
    t = Interval(*BIAS_BRACKET)
    half_curvature = 1-S*q+S*q*t-q*q*(1+a**(-1))*(1-t)**2/2
    strong_derivative = (
        -S*q*a*t**3/3 + q*q*(Q(1, 2)+a/6-a*t+(a+1)*((1-t)**4-4*(1-t)**3)/12)
    )
    d = Q(3, 10)
    inactive = S*S*d*d + 2*S*q*d**3/3 + q*q*d**4/12
    change = VARIANCE*(q+half_curvature)-2*strong_derivative+q*(d-q)**2/8+S*inactive/2
    assert change.hi < Q(-4, 1000)


if __name__ == "__main__":
    K, scale = check_local_comparison()
    exterior, near = check_exterior(K)
    check_instability(scale)
    print(f"exact exterior boxes {exterior} and {near}; strict angular improvement verified")
