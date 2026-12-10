"""Certify the five-cycle angular supporting line by rational bounds."""

from fractions import Fraction as Q

import sympy as sp

from verify_five_line_cap import (
    check_central_curvature,
    check_support_and_tangent,
    hessian_numerators,
    profile_bounds,
    upper_bound,
    bernstein_positive,
)
from verify_four_line_orientations import sqrt_lower


def check_angular_curvature():
    u, w = sp.symbols("u w")
    # F_2(u, u*w) in the active threshold chamber.
    den = (1-u*w)**3+2*u*u*(1-w)**3
    num = (1-u*w)**4*(u*w+2)**2/12
    dx, xx, xy, yy = hessian_numerators(num,den,u,w)
    ax = (1-u*u)*xx-u*dx*den
    box = ((Q(1,4),Q(2,5)), (Q(3,5),Q(7,10)))
    bernstein_positive(-ax,(u,w),box)
    det = sp.Poly(ax,u,w)*sp.Poly(yy,u,w)-sp.Poly(1-u*u,u,w)*sp.Poly(xy,u,w)**2
    bernstein_positive(det,(u,w),box)


def check_angular_tangent_exterior():
    d_lo, d_hi = Q(30901699,10**8), Q(30901700,10**8)
    t_bounds = Q(2060600,10**7), Q(2060601,10**7)
    (gain_lo, _), (m_lo, m_hi) = profile_bounds((d_lo,d_hi),t_bounds,2)
    sin_lo, sin_hi = Q(951,1000), Q(952,1000)
    assert sin_lo**2 < 1-d_hi**2 < 1-d_lo**2 < sin_hi**2
    slope_lo, slope_hi = Q(1088,10000), Q(1090,10000)
    assert slope_lo < -sin_lo*m_hi < -sin_hi*m_lo < slope_hi

    def left_tangent(u):
        return gain_lo + slope_lo*(d_lo-u)

    def right_tangent(u):
        # The integral of the convex inverse square root on [d,u]
        # is bounded above by its trapezoid.
        left = 1/sqrt_lower(1-d_hi*d_hi)
        right = 1/sqrt_lower(1-u*u)
        return gain_lo - slope_hi*(u-d_lo)*(left+right)/2

    def cover(lo, hi, tangent, depth=0):
        if upper_bound(lo) < tangent(hi):
            return
        assert depth < 10
        mid = (lo+hi)/2
        cover(lo,mid,tangent,depth+1)
        cover(mid,hi,tangent,depth+1)

    assert Q(1,3) < left_tangent(Q(1,8))
    cover(Q(1,8),Q(1,4),left_tangent)
    cover(Q(2,5),Q(19,25),right_tangent)
    assert upper_bound(Q(19,25)) < right_tangent(Q(9,10))

    # At u=9/10 the transformed threshold polynomial has negative
    # derivative for w>=0, making the bisection at this point valid.
    u = Q(9,10)
    assert 7-6*u-4*u*u+(1+2*u)**2/9 < 0
    assert (Q(1,3)-upper_bound(u))/2 > Q(2,25)


if __name__ == "__main__":
    # Includes the threshold-root chamber and rational d,t* brackets.
    check_support_and_tangent()
    check_central_curvature()
    check_angular_curvature()
    check_angular_tangent_exterior()
    print("five-cycle tangent: exact angular signs and global ratio bounds passed")
