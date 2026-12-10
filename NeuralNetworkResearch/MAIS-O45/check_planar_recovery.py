"""Exact arithmetic checks for the finite-width planar recovery argument."""

from fractions import Fraction as F
from itertools import combinations, product
from math import factorial


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1]


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def unit(half_angle_tangent):
    t = half_angle_tangent
    return (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)


def code(h, rays, tau):
    """Enumerate zero, one and two supporting rays, accepting by primal and dual KKT."""
    candidates = [({}, h)]
    for i, u in enumerate(rays):
        a = dot(u, h) - tau
        if a > 0:
            candidates.append(({i: a}, (h[0] - a * u[0], h[1] - a * u[1])))
    for i, j in combinations(range(len(rays)), 2):
        u, v = rays[i], rays[j]
        area = det(u, v)
        if area == 0:
            continue
        y = tau * (v[1] - u[1]) / area, tau * (u[0] - v[0]) / area
        z = h[0] - y[0], h[1] - y[1]
        a, b = det(z, v) / area, det(u, z) / area
        if min(a, b) > 0:
            candidates.append(({i: a, j: b}, y))
    for coeffs, y in candidates:
        if all(dot(u, y) <= tau for u in rays):
            z = h[0] - y[0], h[1] - y[1]
            gain = dot(z, z)
            assert gain == dot(h, h) - dot(y, y) - 2 * tau * sum(coeffs.values())
            return gain, coeffs, y
    raise AssertionError("No KKT-optimal code found")


def check_quadrant_calculus():
    rays = tuple(map(unit, (F(1, 6), F(1, 3), F(1, 2), F(2, 3))))
    full, tail, edge = rays, rays[1:], rays[:2]
    extreme = rays[-1]
    strict_rotations = 0
    for tau, x, y in product((F(1), F(11, 10), F(5, 4)), range(13), range(13)):
        h = F(x, 12), F(y, 12)
        gain, coeffs, residual = code(h, full, tau)
        edge_loss = code(h, edge, tau)[0] - code(h, (edge[1],), tau)[0]
        assert gain - code(h, tail, tau)[0] == edge_loss
        derivative = coeffs.get(len(rays) - 1, 0) * det(extreme, residual)
        singleton_derivative = max(0, dot(extreme, h) - tau) * det(extreme, h)
        assert derivative >= singleton_derivative
        strict_rotations += derivative > singleton_derivative
        for i in coeffs:
            assert dot(rays[i], h) >= tau + coeffs[i]
        wide = code(h, (edge[0], rays[2]), tau)[0] - code(h, (rays[2],), tau)[0]
        assert edge_loss <= wide
    assert strict_rotations > 0
    print("507 rational KKT instances passed edge deletion and rotation inequalities")


def check_singleton_integral():
    # Expand the polynomial integrand after scaling the active triangle to a unit simplex.
    squared_residual = {(0, 0): 1, (1, 0): -2, (0, 1): -2,
                        (2, 0): 1, (1, 1): 2, (0, 2): 1}
    for q, tau, angle in product((F(1, 5), F(3, 4)), (F(1), F(6, 5)),
                                 (F(1, 4), F(1, 3), F(2, 3))):
        a, b = unit(angle)
        p, k, s = a + b, a * b, 1 - q
        c = p - tau
        assert c > 0
        density = {(0, 0): s * s, (1, 0): q * s * c / a,
                   (0, 1): q * s * c / b, (1, 1): q * q * c * c / k}
        integral = 0
        for (i, j), w in density.items():
            for (l, m), z in squared_residual.items():
                v, t = i + l, j + m
                moment = F(factorial(v) * factorial(t), factorial(v + t + 2))
                integral += w * z * moment
        expected = q**2 * (s**2 * c**4 / (12*k) + s*q*p*c**5 / (60*k**2)
                           + q**2*c**6 / (360*k**2))
        assert q**2 * c**4 * integral / k == expected
    print("12 exact simplex integrals matched the directional gain formula")


def check_width_margin():
    mass = F(1, 50) * F(2, 25) * F(1, 50) * F(13, 25)
    deficit = F(1, 25)**2 - (F(26, 25) - F(40, 39))**2
    assert F(24, 25)**2 + F(2, 5)**2 == F(26, 25)**2
    assert F(12, 25) / F(24, 25) == F(1, 2)
    assert 7 < F(8, 3)**2 and 5 > F(20, 9)**2
    assert (6 + F(8, 3)) / (4 * F(20, 9)) == F(39, 40)
    assert mass * deficit > F(80, 65536**2)
    print("Exact rational oracle deficit certifies the 65536-width example")


if __name__ == "__main__":
    check_singleton_integral()
    check_quadrant_calculus()
    check_width_margin()
