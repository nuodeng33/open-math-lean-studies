"""Check the length and loss margins for the uniform subunit one-excess bound."""

from fractions import Fraction as Q

import sympy as sp

from verify_equilateral_tangent_slab import SHAPE, Uncertified, row_moments, verify_tied_ratio_cap
from verify_four_line_cap import bernstein_lower_bound
from verify_four_line_local_switch import Interval, interval_evaluator


def variance(q):
    return q/3-q*q/4


def verify_ratio_domain(H, C, q, b, lower, upper, gap):
    """Use a feasible equilateral bias to extend the competitive length bound."""
    origin = Q(2, 3)
    bias = 5*q/4-sp.Rational(11, 24)
    assert 0 < bias.subs(q, lower) < bias.subs(q, upper) < sp.Rational(1, 2)
    H, C = (sp.cancel(moment.subs(b, bias)) for moment in (H, C))
    loss = sp.cancel(q-3*C*C/H)
    numerator, denominator = (sp.Poly(poly.subs(q, q+origin), q).as_expr()
                              for poly in sp.fraction(loss))
    pending = [(lower, upper, 0)]
    accepted = 0
    while pending:
        lo, hi, depth = pending.pop()
        evaluate = interval_evaluator({q: Interval(lo-origin, hi-origin)})
        try:
            trial_upper = (evaluate(numerator)/evaluate(denominator)).hi
            verify_tied_ratio_cap(lo, min(variance(lo), variance(hi)), trial_upper+gap, Q(7))
        except (AssertionError, Uncertified):
            assert depth < 10, (lo, hi)
            midpoint = (lo+hi)/2
            pending.extend(((lo, midpoint, depth+1), (midpoint, hi, depth+1)))
        else:
            accepted += 1
    return accepted


def main():
    u, v, b, q = SHAPE
    shape = {u: sp.Rational(1, 2), v: sp.Rational(1, 2)}
    H, C = (sp.cancel(moment.subs(shape)) for moment in row_moments(False, False))
    lower, upper = Q('.605'), Q('.69999')
    gap, coherence_gap = Q(3, 10000), Q(1, 25000)

    # Where a row replay uses its default ratio bound, it covers at least 7.
    margin = sp.Poly((q-Q(17, 20)*variance(q))*H-3*C*C, q, b)
    for slab in ((lower, Q('.62499')), (Q('.62499'), upper)):
        for index in range(4):
            bias_span = (Q(index, 8), Q(index+1, 8))
            assert bernstein_lower_bound(margin, (q, b), (slab, bias_span)) > 0
    assert (1-Q('.079'))**2 < Q(17, 20)
    assert Q('.635')**2 < Q(17, 20)*(1-3*upper/4)
    assert (1+Q('.635'))/(1-Q('.635'))/Q('.079') > 49

    accepted = verify_ratio_domain(H, C, q, b, lower, upper, gap)
    assert Q(11, 2000)*(Q(57, 100)-Q(9, 32)-Q(6, 81)) > gap
    assert Q(1, 400)*(Q(5, 8)-Q(1, 2)) > gap
    assert Q(1, 3)-lower/4 < Q(1, 3)*Q(6, 8)**2
    assert 2*7**2 < 10**2
    assert Q(20, 3)*coherence_gap+100*coherence_gap**2 < gap
    print(f"Exact collinear gain margin and {accepted} ratio-cover slabs: PASS")


if __name__ == "__main__":
    main()
