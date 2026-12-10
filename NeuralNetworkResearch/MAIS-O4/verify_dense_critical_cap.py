"""Exact dense-regime comparison of collinear rows and the simplex witness."""

from fractions import Fraction as Q

import sympy as sp

from verify_four_line_cap import bernstein_lower_bound


def cover_nonnegative(poly, variables, box, depth=0):
    if bernstein_lower_bound(poly, variables, box) >= 0:
        return 1
    assert depth < 12
    axis = depth % 2
    lo, hi = box[axis]
    mid = (lo+hi)/2
    left, right = list(box), list(box)
    left[axis], right[axis] = (lo,mid), (mid,hi)
    return (
        cover_nonnegative(poly, variables, left, depth+1)
        + cover_nonnegative(poly, variables, right, depth+1)
    )


def check_uniform_rank_one_bound():
    r, t, w = sp.symbols("r t w")
    gx = sp.Rational(1,4)+1/(12*(1+r*r))+sp.Rational(1,10000)
    gy = sp.Rational(1,4)+r*r/(12*(1+r*r))
    box = ((Q(0),Q(1)), (Q(0),Q(1)))
    counts = []
    # Substitute w in [0,1] for each threshold chamber. Each signed
    # upper-end term below is either nonnegative or identically clipped.
    for threshold, v, p, factor in (
        (r*w, 1-t, r-t, 1),
        (r+(1-r)*w, 1-t, 0, 1),
        (1+r*w, 0, 0, r**3*(1-w)**4),
    ):
        u = 1+r-t
        h = (u**4-v**4-p**4)/(12*r)
        cx = (u**3-v**3)/(6*r)-h/2
        cy = (u**3-p**3)/(6*r)-h/(2*r)
        for gain, moment in ((gx,cx),(gy,cy)):
            # Remove the common nonnegative denominator/vanishing factor.
            reduced = ((gain*h-moment**2)*144*(1+r*r)).subs(t,threshold)/factor
            poly = sp.Poly(sp.cancel(reduced),r,w)
            counts.append(cover_nonnegative(poly,(r,w),box))
    assert counts == [14,1,1,1,1,1]


def check_simplex_comparison():
    x, y, d = sp.symbols("x y d", positive=True)
    for k in (2,3):
        direct = sp.integrate(sp.integrate((d-x-y)**k,(y,0,d-x)),(x,0,d))
        assert sp.cancel(direct-d**(k+2)/((k+1)*(k+2))) == 0
    q_min = Q(2999,3000)
    assert q_min/4608-Q(1,10000)-(1-q_min)/(3*q_min) > 0


if __name__ == "__main__":
    check_uniform_rank_one_bound()
    check_simplex_comparison()
    print("dense critical cap: exact collinear lower bound and simplex separation passed")
