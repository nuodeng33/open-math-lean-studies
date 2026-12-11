"""Locate the first degenerate angular quadratic of the balanced pair."""

from fractions import Fraction as Q

import sympy as sp

from verify_first_cap_pair_crossing import balanced_pair_moments
from verify_four_line_local_switch import Interval, interval_evaluator
from verify_one_excess_angular_instability import moments


def proposed_root(probe, q, lower, upper):
    for _ in range(32):
        midpoint = (lower+upper)/2
        if probe(q, midpoint) > 0:
            lower = midpoint
        else:
            upper = midpoint
    return Q(round(10**9*(lower+upper)/2), 10**9)


def main():
    q, r, b, d = sp.symbols("q r b d")
    H, C = moments(sp.Integer(1), r, b, False, True, q)
    h, c = balanced_pair_moments(q, b)
    a = c/h
    stationarity = sp.cancel(2*c.diff(b)*h-c*h.diff(b))
    sparsity = 1-q
    variance = q/3-q*q/4
    inactive = sparsity**2*d**2+2*sparsity*q*d**3/3+q*q*d**4/12
    singleton = q*(d-q)**2/8+sparsity*inactive/2
    singleton_stationarity = -singleton.diff(d)
    half_curvature = h.diff(b, 2)/2-c.diff(b, 2)/a
    off_derivative = a*H.diff(r).subs(r, 1)-2*C.diff(r).subs(r, 1)
    diagonal = sp.cancel(variance*(q+half_curvature))
    angular = sp.cancel(diagonal-2*off_derivative+singleton)
    probes = [sp.lambdify((q, variable), expr, modules="math")
              for variable, expr in ((b, stationarity), (d, singleton_stationarity))]

    qmid, bmid, dmid = Q('.545'), Q('.165'), Q('.281')
    center = {q: q+qmid, b: b+bmid, d: d+dmid}
    expressions = (
        stationarity, singleton_stationarity, stationarity.diff(q), stationarity.diff(b),
        diagonal, angular, angular.diff(q), angular.diff(b),
        h, c, h.diff(b), c.diff(b), h.diff(b, 2), c.diff(b, 2), h.diff(b, 3), c.diff(b, 3),
        *(moment.diff(r, nr).diff(b, nb).subs(r, 1)
          for moment in (H, C) for nr, nb in ((1, 0), (2, 0), (1, 1))),
    )
    centered = []
    for expr in expressions:
        numerator, denominator = sp.fraction(sp.cancel(expr))
        centered.append(tuple(sp.Poly(poly.subs(center), q, b, d).as_expr()
                              for poly in (numerator, denominator)))

    def enclose(index, bounds):
        evaluate = interval_evaluator(bounds)
        numerator, denominator = map(evaluate, centered[index])
        return numerator/denominator

    def verify_slab(left, right, expected_sign=None, check_cubic=False):
        activation = Interval(left-qmid, right-qmid)
        midpoint = float((left+right)/2)
        radius = 4*(right-left)+Q(1, 10**7)
        guesses = [proposed_root(probes[0], midpoint, .13, .21),
                   proposed_root(probes[1], midpoint, .25, .32)]
        roots = {q: activation}
        for i, (variable, origin, guess) in enumerate(zip((b, d), (bmid, dmid), guesses)):
            lower, upper = guess-radius, guess+radius
            assert 0 < lower <= upper < (1 if variable == b else left)
            assert enclose(i, {q: activation, variable: Interval.point(lower-origin)}).lo > 0
            assert enclose(i, {q: activation, variable: Interval.point(upper-origin)}).hi < 0
            roots[variable] = Interval(lower-origin, upper-origin)

        qb, bb = (enclose(i, roots) for i in (2, 3))
        assert bb.hi < 0 and enclose(4, roots).lo > 0
        slope = enclose(6, roots)-enclose(7, roots)*qb/bb
        assert slope.hi < -Q(3, 10), (left, right, slope)
        if expected_sign is not None:
            assert (expected_sign*enclose(5, roots)).lo > 0

        h, c, hb, cb, hbb, cbb, hbbb, cbbb, hr, hrr, hrb, cr, crr, crb = (
            enclose(i, roots) for i in range(8, len(centered))
        )
        amp = c/h
        zz = 2*amp**2*hbb-4*amp*cbb
        yy = zz-4*(cb-amp*hb)**2/h
        rr = 4*amp*(cr-crr)+amp**2*(2*hrr+4*h-6*hr)
        rz = -4*amp*(crb-cb)+2*amp**2*(hrb-2*hb)
        assert yy.lo > 0 and rr.lo > 0 and (rr*zz-rz**2).lo > 0
        if check_cubic:
            activation, optimum = activation+qmid, roots[d]+dmid
            sparsity = 1-activation
            mean = activation/2
            second = 2*activation/3+2*mean**2
            third = activation/2+2*activation*mean
            tail = (
                third-3*optimum*second+3*optimum**2*activation-optimum**3
                + sparsity**2*optimum**3+sparsity*activation*optimum**4/2
                + activation**2*optimum**5/20
            )
            slope_change = Q(3, 2)*(activation-optimum)
            rzzz = hbbb/amp-2*cbbb/amp**2
            cubic = (4*slope_change*(amp*hr-2*cr)
                     - rzzz*activation*sparsity**2/12-2*activation*tail/3)
            assert cubic.hi < -Q(1, 200)

    lo, hi = Q('.53'), Q('.56')
    slabs = 256
    for i in range(slabs):
        verify_slab(lo+(hi-lo)*i/slabs, lo+(hi-lo)*(i+1)/slabs)
    root_lo, root_hi = Q('.5511'), Q('.5512')
    for sample, sign in ((root_lo, 1), (root_hi, -1)):
        verify_slab(sample, sample, sign)
    for i in range(16):
        verify_slab(root_lo+(root_hi-root_lo)*i/16, root_lo+(root_hi-root_lo)*(i+1)/16,
                    check_cubic=True)
    print(f"Decreasing angular margin on {slabs} exact slabs; unique zero in (.5511,.5512)")
    print("Cubic descent at the zero checked on 16 exact slabs")


if __name__ == "__main__":
    main()
