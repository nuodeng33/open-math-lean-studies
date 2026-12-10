"""Separate an interior four-line frame from every saturated frame at c=cos(pi/5)."""

from fractions import Fraction as Q

import sympy as sp

from verify_four_line_cap import bernstein_positive, threshold_derivative_numerator, upper_bound
from verify_five_line_cap import (
    check_central_curvature,
    check_support_and_tangent,
    check_tangent_exterior,
    hessian_numerators,
    profile_bounds,
)


def check_single_leak_tangent():
    u, w = sp.symbols("u w")
    box = ((Q(1,4),Q(2,5)), (Q(1,2),Q(3,5)))
    bernstein_positive(threshold_derivative_numerator(u,u/2), (u,w), box)
    bernstein_positive(-threshold_derivative_numerator(u,3*u/5), (u,w), box)
    den = (1-u*w)**3+u*u*(1-w)**3
    num = (1-u*w)**4*(u*w+2)**2/12
    _, xx, xy, yy = hessian_numerators(num,den,u,w)
    bernstein_positive(-xx, (u,w), box)
    det = sp.Poly(xx,u,w)*sp.Poly(yy,u,w)-sp.Poly(xy,u,w)**2
    bernstein_positive(det, (u,w), box)

    d = (sp.sqrt(5)-1)/4
    d_bounds = Q(30901699,10**8), Q(30901700,10**8)
    t_bounds = Q(1667750,10**7), Q(1667751,10**7)
    assert (4*d_bounds[0]+1)**2 < 5 < (4*d_bounds[1]+1)**2
    assert sp.sign(sp.expand(threshold_derivative_numerator(d,t_bounds[0]))) == 1
    assert sp.sign(sp.expand(threshold_derivative_numerator(d,t_bounds[1]))) == -1
    (i_lo, i_hi), (slope_lo, slope_hi) = profile_bounds(d_bounds,t_bounds,1)
    check_tangent_exterior(upper_bound,d_bounds[0],i_lo,(slope_lo,slope_hi))
    return i_hi, slope_lo, slope_hi


def check_saturated_lower_bound():
    # Recheck the two-leak tangent used in the bound.
    check_support_and_tangent()
    check_central_curvature()
    i1_hi, m1_lo, m1_hi = check_single_leak_tangent()
    d_bounds = Q(30901699,10**8), Q(30901700,10**8)
    t2_bounds = Q(2060600,10**7), Q(2060601,10**7)
    (_, i2_hi), (m2_lo, m2_hi) = profile_bounds(d_bounds,t2_bounds,2)
    assert m1_hi < m2_lo/2 < 0
    x_hi, y_lo = Q(3013,10000), Q(2391,10000)
    assert -m1_lo < x_hi**2
    assert y_lo**2 < -m2_hi/2
    bound = Q(4,3)-2*(i1_hi+i2_hi)-2*d_bounds[1]*(x_hi-y_lo)**2
    assert bound > Q(542705,10**7) > Q(27,500)


def check_interior_witness():
    c_lo, c_hi = Q(80901699,10**8), Q(80901700,10**8)
    d_lo, d_hi = c_lo-Q(1,2), c_hi-Q(1,2)
    assert (4*c_lo-1)**2 < 5 < (4*c_hi-1)**2
    a, b, t, s = Q(133,100), Q(127,100), Q(1,5), Q(77,500)
    w = Q(351,1000)
    assert d_lo < d_hi < w < c_lo
    # Bound both direction ratios of the weak edge p = sin(alpha)sin(phi)-cw.
    p_hi = Q(2665,10000)
    assert 1-c_hi*c_hi-w*w > 0  # p > 0
    assert (1-c_lo*c_lo)*(1-w*w) < (p_hi+c_lo*w)**2
    into_a, into_b = Q(978,1000)*p_hi, Q(1024,1000)*p_hi
    assert b/a < Q(978,1000)**2 and a/b < Q(1024,1000)**2

    def own(length, threshold):
        return (
            Q(1,3)-length*(1-threshold)**2*(threshold+2)/3
            +length**2*(1-threshold)**3/3
        )

    def leak(ratio, threshold):
        return max(Q(0),ratio-threshold)**3/ratio

    upper = 2*(
        own(a,t)+own(b,s)+a*a*(leak(w,t)+leak(into_a,t))/3
        +b*b*leak(into_b,s)/3
    )
    assert upper < Q(536937,10**7) < Q(27,500)


if __name__ == "__main__":
    check_saturated_lower_bound()
    check_interior_witness()
    print("four-line interior: rationally separated from the saturated endpoint")
