"""Exact sign and derivative certificates for the first-cap balanced-pair comparison."""

from fractions import Fraction as Q

import sympy as sp

from verify_equilateral_tangent_slab import SHAPE, row_moments
from verify_four_line_cap import bernstein_lower_bound
from verify_four_line_local_switch import Interval, interval_evaluator


def balanced_pair_moments(q, b):
    S = 1-q
    C = S*q/3 + q*q/8 + (S*q/2+q*q/3)*b + q*q*(b*b/4-b**3/6+b**4/24)
    H = q/3-q*q/4 + 2*(S*q/2+q*q/6)*b + (S*S+S*q+q*q/2)*b*b + q*b**3/3-q*q*b**4/12
    return sp.expand(H), sp.expand(C)


def verify_root_tube(H, C, q, b, span, proxy, radius):
    stationary = sp.expand(2*C.diff(b)*H-C*H.diff(b))
    assert 0 < proxy.subs(q, span[0])-radius < proxy.subs(q, span[1])+radius < Q(1, 2)
    for sign in (1, -1):
        boundary = sp.Poly(sign*stationary.subs(b, proxy-sign*radius), q, b)
        assert bernstein_lower_bound(boundary, (q, b), (span, (Q(0), Q(1)))) > 0
    derivative = sp.Poly(-stationary.diff(b).subs(b, proxy+b), q, b)
    assert bernstein_lower_bound(derivative, (q, b), (span, (-radius, radius))) > 0
    return stationary


def profiled_loss_at(H, C, stationary, count, q, b, activation):
    root = sp.Poly(stationary.subs(q, activation), b)
    lo, hi = Q(0), Q(1, 2)
    assert root.eval(lo) > 0 > root.eval(hi)
    for _ in range(45):
        midpoint = (lo+hi)/2
        if root.eval(midpoint) > 0:
            lo = midpoint
        else:
            hi = midpoint
    evaluate = interval_evaluator({b: Interval(lo, hi)})
    h, c = (evaluate(moment.subs(q, activation)) for moment in (H, C))
    return count*activation/3-count*c*c/h


def verify_higher_activations(q, b, shape, lower_triangle):
    """Bound every balanced pair by a piecewise rational equilateral trial."""
    upper_triangle = tuple(sp.cancel(moment.subs(shape)) for moment in row_moments(True, True))
    H_pair, C_pair = balanced_pair_moments(q, b)
    schedules = (
        ('.525', '.7', 5*q/4-Q(11, 24), lower_triangle),
        ('.7', '.77', ('.4167', '.4983'), lower_triangle),
        ('.77', '.775', Q(1, 2), lower_triangle),
        ('.775', '.85', ('.504', '.588'), upper_triangle),
        ('.85', '.92', ('.588', '.662'), upper_triangle),
        ('.92', '.97', ('.662', '.7108'), upper_triangle),
        ('.97', '1', ('.7108', '.7387'), upper_triangle),
    )
    accepted = 0
    for start, end, trial, (H, C) in schedules:
        lo, hi = Q(start), Q(end)
        if isinstance(trial, tuple):
            left, right = map(Q, trial)
            trial = left+(right-left)*(q-lo)/(hi-lo)
        trial = sp.sympify(trial)
        lower_chamber = (H, C) == lower_triangle
        limit_lo, limit_hi = (Q(0), Q(1, 2)) if lower_chamber else (Q(1, 2), Q(1))
        assert limit_lo <= trial.subs(q, lo) <= trial.subs(q, hi) <= limit_hi
        H_trial, C_trial = (sp.expand(moment.subs(b, trial)) for moment in (H, C))
        margin = sp.Poly((3*C_trial**2-q*H_trial/3)*H_pair-2*C_pair**2*H_trial, q, b)
        pending = [(((lo, hi), (Q(0), Q(1))), 0)]
        while pending:
            box, depth = pending.pop()
            if bernstein_lower_bound(margin, (q, b), box) > 0:
                accepted += 1
                continue
            assert depth < 16, box
            axis = 0 if 5*(box[0][1]-box[0][0]) > box[1][1]-box[1][0] else 1
            left, right = box[axis]
            mid = (left+right)/2
            pending.extend(((box[:axis]+(piece,)+box[axis+1:], depth+1)
                            for piece in ((left, mid), (mid, right))))
    return accepted


def main():
    u, w, b, q = SHAPE
    span = Q('.52'), Q('.525')
    lower = span[0]
    triangle_shape = {u: Q(1, 2), w: Q(1, 2)}
    triangle = tuple(sp.cancel(moment.subs(triangle_shape)) for moment in row_moments(False, False))
    profiles = [
        (balanced_pair_moments(q, b), 2, Q('.12609')+Q('1.2697')*(q-lower), Q('.00008')),
        (triangle, 3, Q('.1896')+Q('1.204')*(q-lower), Q('.000025')),
    ]
    exact_profiles = []
    derivative_models = []
    for (H, C), count, proxy, radius in profiles:
        stationary = verify_root_tube(H, C, q, b, span, proxy, radius)
        exact_profiles.append((H, C, stationary, count))
        numerator = count*(H**2/3-2*C*C.diff(q)*H+C**2*H.diff(q))
        denominator = H**2
        centered = tuple(sp.Poly(moment.subs(b, proxy+b).subs(q, q+lower), q, b).as_expr()
                         for moment in (numerator, denominator))
        derivative_models.append((centered, radius))

    n = 16
    for i in range(n):
        interval = Interval((span[1]-lower)*i/n, (span[1]-lower)*(i+1)/n)
        slopes = []
        for (numerator, denominator), radius in derivative_models:
            evaluate = interval_evaluator({q: interval, b: Interval(-radius, radius)})
            slopes.append(evaluate(numerator)/evaluate(denominator))
        assert (slopes[0]-slopes[1]).lo > Q(1, 20)

    for activation, sign in ((Q('.5218'), -1), (Q('.5219'), 1)):
        pair, triangle_value = (profiled_loss_at(*args, q, b, activation) for args in exact_profiles)
        assert (sign*(pair-triangle_value)).lo > 0
    print(f"Strict derivative sign in {n} slabs and pair crossing in (.5218,.5219): PASS")
    leaves = verify_higher_activations(q, b, triangle_shape, triangle)
    print(f"Strict equilateral improvement over every balanced pair in {leaves} upper-range boxes: PASS")


if __name__ == "__main__":
    main()
