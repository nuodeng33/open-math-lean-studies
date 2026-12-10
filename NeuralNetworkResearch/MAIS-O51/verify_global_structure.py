"""Exact checks of O51 chamber moments, finite witnesses and clipping gains."""

from fractions import Fraction as F
from itertools import product


def moment_numerators(a, g, z, q, power):
    """Return 12*a*g*T and 24*a*a*g*U from a corner-power function."""
    s = 1 - q
    own = power(z + a, 3) - power(z, 3)
    cross = power(z + g, 3) - power(z, 3)
    square = (power(z + a + g, 4) - power(z + a, 4)
              - power(z + g, 4) + power(z, 4))
    second = (12 * a * g * s * s * power(z, 2)
              + 4 * s * q * (g * own + a * cross) + q * q * square)
    top_edge = power(z + a + g, 3) - power(z + a, 3)
    first = (4 * s * q * g * (3 * a * power(z + a, 2) - own)
             + q * q * (4 * a * top_edge - square))
    return second, first


def moments(a, g, z, q):
    """Squared output and target-output moment from truncated corner powers."""
    second, first = moment_numerators(a, g, z, q, lambda x, n: max(x, 0) ** n)
    return second / (12 * a * g), first / (24 * a * a * g)


def polygon_moments(a, g, z, q):
    """Independent quadrature, exact for quadratics on the clipped simplex."""
    origin, east, north, corner = [(F(x), F(y)) for x, y in
                                    [(0, 0), (1, 0), (0, 1), (1, 1)]]

    def level(p):
        return a * p[0] + g * p[1] + z

    def interpolate(p, r, t):
        return tuple(x + t * (y - x) for x, y in zip(p, r))

    def cut(p, r):
        return interpolate(p, r, level(p) / (level(p) - level(r)))

    def quadrature(integrand):
        def edge(p, r):
            if max(level(p), level(r)) <= 0:
                return F(0)
            if level(p) < 0:
                p = cut(p, r)
            if level(r) < 0:
                r = cut(p, r)
            length = sum(abs(x - y) for x, y in zip(p, r))
            mid = interpolate(p, r, F(1, 2))
            return length * (integrand(p) + 4 * integrand(mid) + integrand(r)) / 6

        # Clip the square against its one relevant half-plane.
        vertices = [origin, east, corner, north]
        clipped = []
        for p, r in zip(vertices, vertices[1:] + vertices[:1]):
            if level(p) >= 0:
                clipped.append(p)
            if level(p) * level(r) < 0:
                clipped.append(cut(p, r))
        total = F(0)
        for j in range(1, len(clipped) - 1):
            p, r, u = clipped[0], clipped[j], clipped[j + 1]
            area = abs((r[0] - p[0]) * (u[1] - p[1])
                       - (r[1] - p[1]) * (u[0] - p[0])) / 2
            midpoints = [interpolate(v, w, F(1, 2)) for v, w in
                         [(p, r), (r, u), (u, p)]]
            total += area * sum(map(integrand, midpoints)) / 3
        s = 1 - q
        return (s * s * integrand(origin) + s * q * (edge(origin, east)
                + edge(origin, north)) + q * q * total)

    return (quadrature(lambda p: max(level(p), 0) ** 2),
            quadrature(lambda p: p[0] * max(level(p), 0)))


def verify():
    checked = 0
    for t in [F(1, 2), F(1), F(3, 2)]:
        for a, g in [(F(1), -t), (t, F(-1))]:
            knots = sorted({-a, F(0), -a - g, -g})
            probes = knots + [(l + r) / 2 for l, r in zip(knots, knots[1:])]
            probes += [knots[0] - 1, knots[-1] + 1]
            for z, q in product(probes, [F(1, 100), F(1, 2), F(9999, 10000)]):
                assert moments(a, g, z, q) == polygon_moments(a, g, z, q)
                checked += 1

    for importance in [F(1, 4), F(2, 3), F(1), F(3, 2), F(4)]:
        m = min(F(1), importance)
        kappa = m / max(F(1), importance)
        r = F(m, 2)
        det = importance - r * r
        a = importance * (1 - r) / det
        d = (importance - r) / det
        f = (1 - a) ** 2 + importance * (1 - d) ** 2 + 2 * r * a * d
        assert m - f == m / (4 - kappa)

    q = F(1, 100)
    a, d, importance, r = F(14, 15), F(8, 15), F(1, 4), F(1, 8)
    f = (1 - a) ** 2 + importance * (1 - d) ** 2 + 2 * r * a * d
    trial = f + q * (1 + importance)
    assert f == F(11, 60) and trial == F(47, 240)
    assert trial < (1 - 3 * q / 4) * F(5, 24) == F(397, 1920)
    assert trial < (1 - 3 * q / 4) * importance == F(397, 1600)

    q = F(9999, 10000)
    delta = 3 * q * q * (2 - 3 * q / 2) ** 4 / 3200
    assert q * (1 - q) / 3 + F(8, 25 * 32768) < 3 * q * q / 51200 <= delta
    # At q=1 there is only the uniform square. Row 1 saves precisely delta.
    second, first = polygon_moments(F(4, 5), F(-2, 5), F(3, 10), F(1))
    clipped_error = F(1, 3) - 2 * first + second
    linear_error = ((1 - F(4, 5)) ** 2 + F(2, 5) ** 2) / 12
    assert linear_error - clipped_error == F(3, 51200)
    assert 3 * F(399, 400) ** 2 / 16384 > F(1, 7200)
    print(f"{checked} chamber moment comparisons, 5 sparse gaps, "
          "both finite witnesses and the dense clipping gain passed.")


if __name__ == "__main__":
    verify()
