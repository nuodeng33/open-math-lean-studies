"""Exact sign and derivative certificates for the first-cap balanced-pair comparison."""

from fractions import Fraction as Q

import sympy as sp

from verify_equilateral_tangent_slab import SHAPE, row_moments
from verify_four_line_cap import bernstein_lower_bound
from verify_four_line_local_switch import Interval, interval_evaluator
from verify_one_excess_angular_instability import moments as pair_row_moments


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


def verify_pair_local_stability(q, b):
    """Check tied pair shape, bias and angular stability on a closed range."""
    r, ratio = sp.symbols("r ratio")
    lo, hi = Q(0), Q('.53')
    H, C = pair_row_moments(sp.Integer(1), r, b, False, True, q)
    H0, C0 = (sp.cancel(expr.subs(r, 1)) for expr in (H, C))
    assert (H0, C0) == balanced_pair_moments(q, b)
    stationary = sp.cancel((2*C0.diff(b)*H0-C0*H0.diff(b)).subs(b, q*q*ratio)/q**3)
    probe = sp.lambdify((q, ratio), stationary, modules="math")
    derivatives = ((0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2))
    expressions = [stationary]
    for moment in (H, C):
        for nr, nb in derivatives:
            value = moment.diff(r, nr).diff(b, nb).subs(r, 1).subs(b, q*q*ratio)
            # Keep the sparse-limit factors before enclosing any interval.
            expressions.append(sp.cancel(value/q) if nb < 2 else value)
    centers = [Q(i, 20) for i in range(12)]
    centered = [[sp.Poly(expr.subs(q, q+center), q, ratio).as_expr()
                 for expr in expressions] for center in centers]

    pending = [(lo, hi, 0)]
    accepted = 0
    while pending:
        left, right, depth = pending.pop()
        midpoint = (left+right)/2
        center_index = round(20*midpoint)
        center, polys = centers[center_index], centered[center_index]
        local = Interval(left-center, right-center)
        activation = Interval(left, right)
        lower, upper = .09, .56
        for _ in range(28):
            guess = (lower+upper)/2
            if probe(float(midpoint), guess) > 0:
                lower = guess
            else:
                upper = guess
        guess = Q(round(10**8*(lower+upper)/2), 10**8)
        radius = Q(1, 50000)+4*(right-left)
        roots = Interval(guess-radius, guess+radius)
        beta = activation**2*roots
        sign_check = 0 < roots.lo and beta.hi < 1 and all(
            (sign*interval_evaluator({q: local, ratio: Interval.point(guess+sign*radius)})(polys[0])).hi < 0
            for sign in (-1, 1)
        )
        if sign_check and right-left < Q(1, 200):
            evaluate = interval_evaluator({q: local, ratio: roots})
            h, hr, hb, hrr, hrb, hbb, c, cr, cb, crr, crb, cbb = map(evaluate, polys[1:])
            assert h.lo > 0 and c.lo > 0
            a = c/h
            # Symmetric bias direction and the ratio/antisymmetric-bias block,
            # with rr and rz divided by q.
            zz = 2*a**2*hbb-4*a*cbb
            yy = zz-4*activation*(cb-a*hb)**2/h
            rr = 4*a*(cr-crr)+a**2*(2*hrr+4*h-6*hr)
            rz = -4*a*(crb-cb)+2*a**2*(hrb-2*hb)
            v_over_q = Q(1, 3)-activation/4
            half_curvature = hbb/2-cbb/a
            off_derivative = a*hr-2*cr
            angular_over_q = (v_over_q*(activation+half_curvature)).lo-2*max(0, off_derivative.hi)
            if yy.lo > 0 and rr.lo > 0 and (rr*zz-activation*rz**2).lo > 0 and angular_over_q > Q(1, 10000):
                accepted += 1
                continue
        assert depth < 17, (left, right)
        pending.extend(((midpoint, right, depth+1), (left, midpoint, depth+1)))
    print(f"Strict tied-pair and angular stability in {accepted} exact slabs: PASS")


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
    verify_pair_local_stability(q, b)


if __name__ == "__main__":
    main()
