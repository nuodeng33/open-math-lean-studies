"""Exact slope and curvature signs for the five-line packing cap."""

from fractions import Fraction as Q
from functools import cache

import sympy as sp

from verify_four_line_cap import bernstein_positive, upper_bound as single_leak_upper


def derivative_sign(u, t):
    return 2*(1-u)*(u-t)**2*(t+2) - t*(u*(1-t)**3 + 2*(u-t)**3)


def numerator(t):
    return 4 - 3*t*t - t**3


def leakage(u, t, multiplicity=2):
    return multiplicity*(u-t)**3 / (u*(1-t)**3)


@cache
def upper_bound(u):
    lo, hi = Q(0), u
    for _ in range(19):
        mid = (lo+hi)/2
        if derivative_sign(u, mid) > 0:
            lo = mid
        else:
            hi = mid
    return numerator(lo)/(12*(1+leakage(u, hi)))


def profile_bounds(u_bounds, t_bounds, multiplicity):
    """Outward gain and slope bounds when the optimal threshold lies in the box."""
    u_lo, u_hi = u_bounds
    t_lo, t_hi = t_bounds
    assert 0 < t_lo <= t_hi < u_lo <= u_hi < 1
    num_lo, num_hi = numerator(t_hi), numerator(t_lo)
    leak_lo = 1 + leakage(u_lo, t_hi, multiplicity)
    leak_hi = 1 + leakage(u_hi, t_lo, multiplicity)
    gain = num_lo/(12*leak_hi), num_hi/(12*leak_lo)
    slope_mag_lo = (
        num_lo*multiplicity*(u_lo-t_hi)**2*(2*u_lo+t_lo)
        / (12*leak_hi**2*u_hi**2*(1-t_lo)**3)
    )
    slope_mag_hi = (
        num_hi*multiplicity*(u_hi-t_lo)**2*(2*u_hi+t_hi)
        / (12*leak_lo**2*u_lo**2*(1-t_hi)**3)
    )
    return gain, (-slope_mag_hi, -slope_mag_lo)


def check_tangent_exterior(cap, d_lo, i_lo, slopes):
    slope_lo, slope_hi = slopes

    def cover(lo, hi, depth):
        slope = slope_lo if hi > d_lo else slope_hi
        if cap(lo) < i_lo + slope*(hi-d_lo):
            return
        assert depth < 10
        mid = (lo+hi)/2
        cover(lo, mid, depth+1)
        cover(mid, hi, depth+1)

    cover(Q(1,8), Q(1,4), 0)
    cover(Q(2,5), Q(19,25), 0)


def check_support_and_tangent():
    d_lo, d_hi = Q(30901699, 10**8), Q(30901700, 10**8)
    t_lo, t_hi = Q(2060600, 10**7), Q(2060601, 10**7)
    assert (4*d_lo+1)**2 < 5 < (4*d_hi+1)**2
    assert d_lo**2 > 6*Q(1, 8)**2
    assert 6*d_hi**2 < Q(19,25)**2
    d = (sp.sqrt(5)-1)/4
    assert sp.sign(sp.expand(derivative_sign(d, t_lo))) == 1
    assert sp.sign(sp.expand(derivative_sign(d, t_hi))) == -1

    (i_lo, _), (m_lo, m_hi) = profile_bounds((d_lo,d_hi), (t_lo,t_hi), 2)
    assert 5*(Q(1,3)-i_lo) < Q(2,25)
    assert Q(1,3)-single_leak_upper(Q(4,5)) > Q(2,25)
    slope_lo, slope_hi = -Q(11447,100000), -Q(11445,100000)
    assert slope_lo < m_lo < m_hi < slope_hi
    check_tangent_exterior(upper_bound, d_lo, i_lo, (slope_lo,slope_hi))

    # None of the five-input pentagon vertices meet the limiting threshold.
    h_lo, h_hi = Q(80901699,10**8), Q(80901700,10**8)
    assert (4*h_lo-1)**2 < 5 < (4*h_hi-1)**2
    assert h_lo > Q(4,5)
    for own in range(2):
        for pos in range(3):
            for neg in range(3):
                lo = own + pos*d_lo - neg*h_hi
                hi = own + pos*d_hi - neg*h_lo
                assert hi < t_lo or t_hi < lo


def hessian_numerators(num, den, x, y):
    dx = sp.expand(num.diff(x)*den - num*den.diff(x))
    dy = sp.expand(num.diff(y)*den - num*den.diff(y))
    xx = sp.expand(dx.diff(x)*den - 2*dx*den.diff(x))
    xy = sp.expand(dx.diff(y)*den - 2*dx*den.diff(y))
    yy = sp.expand(dy.diff(y)*den - 2*dy*den.diff(y))
    return dx, xx, xy, yy


def check_central_curvature():
    u, w, t = sp.symbols("u w t")
    transformed = sp.cancel((1+w)**4*derivative_sign(u,u*w/(1+w))/u**2)
    expected = (
        4*(1-u) + (7-6*u-4*u*u)*w + (1-u)*(1+2*u)*w*w
        - 3*(1-u)**2*w**3 - (1-u)**3*w**4
    )
    assert sp.expand(transformed-expected) == 0
    assert 7 - 6*Q(19,25) - 4*Q(19,25)**2 > 0

    # F(u, uw) is strictly jointly concave on the threshold box.
    box = ((Q(1,4),Q(2,5)), (Q(3,5),Q(7,10)))
    bernstein_positive(derivative_sign(u,3*u/5), (u,w), box)
    bernstein_positive(-derivative_sign(u,7*u/10), (u,w), box)
    den = (1-u*w)**3+2*u*u*(1-w)**3
    num = (1-u*w)**4*(u*w+2)**2/12
    _, xx, xy, yy = hessian_numerators(num,den,u,w)
    bernstein_positive(-xx,(u,w),box)
    det = sp.Poly(xx,u,w)*sp.Poly(yy,u,w) - sp.Poly(xy,u,w)**2
    bernstein_positive(det,(u,w),box)

    # F(cos(beta), t) is strictly jointly concave near the regular
    # pentagon, and (cos(beta)-t)^3/cos(beta) strictly convex in beta.
    box = ((Q(3,10),Q(8,25)), (Q(1,5),Q(213,1000)))
    den = u*(1-t)**3 + 2*(u-t)**3
    num = u*(1-t)**4*(t+2)**2/12
    dx, xx, xy, yy = hessian_numerators(num,den,u,t)
    angular_xx = (1-u*u)*xx - u*dx*den
    bernstein_positive(-angular_xx,(u,t),box)
    det = sp.Poly(angular_xx,u,t)*sp.Poly(yy,u,t) - sp.Poly(1-u*u,u,t)*sp.Poly(xy,u,t)**2
    bernstein_positive(det,(u,t),box)
    angular_leak = (2*u**3-2*t**3)*(1-u*u) - (2*u**5-3*t*u**4+t**3*u*u)
    bernstein_positive(angular_leak,(u,t),box)


if __name__ == "__main__":
    check_support_and_tangent()
    check_central_curvature()
    print("five-line cap: exact support, tangent, vertex and curvature signs passed")
