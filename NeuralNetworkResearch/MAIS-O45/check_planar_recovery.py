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
        excess = dot(u, h) - tau
        if excess > 0:
            a = excess / dot(u, u)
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


def dual_gain(h, rays, tau):
    """Squared distance to {y : u.y <= tau} by polygon faces and vertices."""
    points = [h]
    for u in rays:
        if dot(u, u):
            s = (dot(u, h) - tau) / dot(u, u)
            points.append((h[0] - s * u[0], h[1] - s * u[1]))
    for u, v in combinations(rays, 2):
        area = det(u, v)
        if area:
            points.append((tau * (v[1] - u[1]) / area, tau * (u[0] - v[0]) / area))
    return min((h[0] - x)**2 + (h[1] - y)**2 for x, y in points
               if all(dot(u, (x, y)) <= tau for u in rays))


def check_mixed_dictionary():
    quadrant = (unit(F(1, 3)), unit(F(1, 2)))
    rays = tuple((sx*x, sy*y) for sx, sy in product((-1, 1), repeat=2) for x, y in quadrant)
    mixed = rays + (rays[0], (F(3, 4), F(0)), (F(0), F(0)))
    grid = (F(-1), -F(4, 5), F(0), F(4, 5), F(1))
    for tau, h in product((F(1), F(5, 4)), product(grid, repeat=2)):
        gain, coeffs, _ = code(h, mixed, tau)
        assert gain == dual_gain(h, mixed, tau)
        assert all(h[0]*mixed[i][0] > 0 and h[1]*mixed[i][1] > 0 for i in coeffs)
        assert gain == dual_gain((abs(h[0]), abs(h[1])), quadrant, tau)
    # A nonunit optimum for the fixed *one-column code problem* strictly loses to normalization.
    short = ((F(3, 4), F(0)),)
    axis = (F(1), F(0))
    assert code(axis, short, F(1, 4))[0] == dual_gain(axis, short, F(1, 4)) == F(4, 9)
    assert dual_gain(axis, (axis,), F(1, 4)) == F(9, 16)
    # Exact active-set transition: a residual on the second facet, with its coefficient zero.
    assert code((F(5, 4), -F(1, 5)), (axis, (F(12, 13), -F(5, 13))), F(1))[1] == {0: F(1, 4)}
    # In the frame with the quadrant diagonal along the first coordinate, this input
    # is strictly interior to the square since (h[0] + abs(h[1]))^2 < 2.
    h = F(297, 260), -F(31, 130)
    left = (F(12, 13), -F(5, 13))
    assert h[0] > abs(h[1]) and (h[0] + abs(h[1]))**2 < 2
    _, coeffs, y = code(h, (left, axis), F(1))
    assert coeffs == {0: F(1, 10), 1: F(1, 20)} and y == (F(1), -F(1, 5))
    assert 2*(coeffs[1]*y[1] - (h[0] - 1)*h[1]) == F(809, 16900)
    print("50 exact mixed-dictionary dual projections plus normalization and rotation fixtures passed")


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


def check_sparse_training_limit():
    # tan((A+B)/2) = (x+y)/(1-xy), so tan(C/2) = (1-xy)/(x+y).
    half_tangents = (F(0), F(1, 4), F(1, 3), F(1, 2), F(2, 3), F(3, 4), F(1))
    count = 0
    for x, y in product(half_tangents, repeat=2):
        if x + y == 0:
            continue
        z = (1 - x*y) / (x+y)
        if not 0 <= z <= 1:
            continue
        a, b, c = cosines = tuple(unit(t)[0] for t in (x, y, z))
        assert sum(k*k for k in cosines) + 2*a*b*c == 1
        assert min(1-a-2*b*c, 1-b-2*c*a, 1-c-2*a*b) >= 0
        excess = sum(2*k*k - k**3 for k in cosines) - 1
        assert excess >= 2*a*b*c*(a+b+c-1) >= 0
        assert (excess == 0) == (sorted(cosines) == [0, 0, 1])
        count += 1
    assert count > 0
    print(f"{count} rational triangle cases passed the sparse-limit equality test")


if __name__ == "__main__":
    check_singleton_integral()
    check_quadrant_calculus()
    check_mixed_dictionary()
    check_width_margin()
    check_sparse_training_limit()
