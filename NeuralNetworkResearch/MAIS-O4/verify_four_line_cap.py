"""Exact signs for the acute pair at the planar four-line cap."""

from fractions import Fraction
from functools import cache
from math import comb

import sympy as sp


Q = Fraction


def threshold_derivative_numerator(u, t):
    return (
        (u + 1)*t**4 + (1 - 7*u)*t**3 + (5*u*u - u + 2)*t*t
        + (-2*u**3 + 5*u*u - 5*u)*t + 2*u*u*(1 - u)
    )


def improvement(u, t):
    leakage = max(Q(0), u - t)**3 / (u*(1 - t)**3)
    return (4 - 3*t*t - t**3) / (12*(1 + leakage))


@cache
def upper_bound(u):
    if u >= 1:
        return 1 / (3*(1 + u*u))
    lo, hi = Q(0), u
    for _ in range(18):
        mid = (lo + hi) / 2
        if threshold_derivative_numerator(u, mid) > 0:
            lo = mid
        else:
            hi = mid
    # The numerator and denominator both decrease with t on this interval.
    return (4 - 3*lo*lo - lo**3) / (12*(1 + (u - hi)**3/(u*(1 - hi)**3)))


def check_outer_ratios():
    cutoff = Q(12117, 25000)
    r_hi = Q(707107, 10**6)
    assert Q(1, 2) < r_hi*r_hi
    assert 2*improvement(r_hi, Q(3667, 10000)) > cutoff
    assert Q(1, 3) + upper_bound(Q(2)) < cutoff

    def cover(lo, hi, depth):
        if upper_bound(lo) + upper_bound(1/(2*hi)) < cutoff:
            return 1
        assert depth < 10
        mid = (lo + hi) / 2
        return cover(lo, mid, depth + 1) + cover(mid, hi, depth + 1)

    assert cover(Q(1, 4), Q(2, 3), 0) == 12


def bernstein_lower_bound(expression, variables, intervals):
    def rational(value):
        numerator, denominator = sp.Rational(value).as_numer_denom()
        return Q(int(numerator), int(denominator))

    def basis(degree, interval):
        lo, hi = map(rational, interval)
        width = hi - lo
        # Bernstein coefficient i of the power (lo + width*x)^k.
        return [
            [
                sum(comb(k,j)*lo**(k-j)*width**j*Q(comb(i,j), comb(degree,j))
                    for j in range(min(i,k) + 1))
                for k in range(degree + 1)
            ]
            for i in range(degree + 1)
        ]

    power = sp.Poly(expression, *variables)
    a, b = map(int, power.degree_list())
    x_basis, y_basis = basis(a, intervals[0]), basis(b, intervals[1])
    coefficients = {index: rational(value) for index, value in power.terms()}
    bounds = []
    for x_row in x_basis:
        partial = [sum(x_row[k]*coefficients.get((k,l), 0) for k in range(a + 1))
                   for l in range(b + 1)]
        for y_row in y_basis:
            bounds.append(sum(x*y for x, y in zip(partial, y_row)))
    return min(bounds)


def bernstein_positive(expression, variables, intervals):
    assert bernstein_lower_bound(expression, variables, intervals) > 0


def check_central_ratios():
    u, t, w = sp.symbols("u t w")
    lo, hi = sp.Rational(1, 3), sp.Rational(2, 5)
    box = ((sp.Rational(2, 3), sp.Rational(3, 4)), (lo, hi))
    den = u*(1 - t)**3 + (u - t)**3
    num = u*(1 - t)**4*(t + 2)**2/12
    nu = sp.expand(num.diff(u)*den - num*den.diff(u))
    nt = sp.expand(num.diff(t)*den - num*den.diff(t))
    p = threshold_derivative_numerator(u, t)
    assert sp.expand(nt - u*(1 - t)**3*(t + 2)*p/4) == 0
    transformed = sp.cancel((1 + w)**4*p.subs(t, u*w/(1 + w)))
    assert sp.expand(transformed/u**2 - (
        2*(1 - u) + (3 - 3*u - 2*u*u)*w
        - (1 - u)**2*w*w - 3*(1 - u)**2*w**3 - (1 - u)**3*w**4
    )).simplify() == 0
    bernstein_positive(p.subs(t, lo), (u, t), box)
    bernstein_positive(-p.subs(t, hi), (u, t), box)
    # Hessian in (log u, t), with the positive common denominator den**3.
    xx = sp.expand(u*u*(nu.diff(u)*den - 2*nu*den.diff(u)) + u*nu*den)
    xt = sp.expand(u*(nu.diff(t)*den - 2*nu*den.diff(t)))
    tt = sp.expand(nt.diff(t)*den - 2*nt*den.diff(t))
    bernstein_positive(-xx, (u, t), box)
    det = sp.Poly(xx, u, t)*sp.Poly(tt, u, t) - sp.Poly(xt, u, t)**2
    bernstein_positive(det, (u, t), box)


def check_vertex_chambers():
    u = sp.sqrt(2)/2
    lo, hi = sp.Rational(36669, 100000), sp.Rational(36672, 100000)
    assert sp.sign(sp.expand(threshold_derivative_numerator(u, lo))) == 1
    assert sp.sign(sp.expand(threshold_derivative_numerator(u, hi))) == -1
    r_lo, r_hi = sp.Rational(707106, 10**6), sp.Rational(707107, 10**6)
    assert r_lo**2 < sp.Rational(1, 2) < r_hi**2
    # Bounds for the optimal squared length A* = C/M. Bound the numerator and each
    # denominator factor by the corresponding endpoint.
    num_lo, num_hi = (1 - hi)**2*(lo + 2)/6, (1 - lo)**2*(hi + 2)/6
    den_lo = ((1 - hi)**3 + (r_lo - hi)**3/r_hi)/3
    den_hi = ((1 - lo)**3 + (r_hi - lo)**3/r_lo)/3
    a_lo, a_hi = sp.Rational(153, 100), sp.Rational(154, 100)
    assert a_lo < num_lo/den_hi < num_hi/den_lo < a_hi
    s_lo, s_hi = sp.Rational(1236, 1000), sp.Rational(1241, 1000)
    assert s_lo**2 < a_lo < a_hi < s_hi**2
    b_lo, b_hi = -a_hi*hi, -a_lo*lo
    # Acute row vertices have positive value exactly when the own input is
    # present, or when its positive partner alone is present.
    assert b_lo + a_lo - r_hi*s_hi > 0
    assert b_lo + r_lo*a_lo > 0
    assert b_hi + r_hi*a_hi - r_lo*s_lo < 0
    assert b_hi < 0
    # The other row has one negative neighbor of each length.
    assert 1 - r_hi*s_hi > 0
    assert 1 - r_lo - r_lo*s_lo < 0


if __name__ == "__main__":
    check_outer_ratios()
    check_central_ratios()
    check_vertex_chambers()
    print("four-line cap: exact ratio exclusion, strict curvature, and vertex signs passed")
