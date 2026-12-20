"""A closed disk of flags on the negative side of the exceptional H wall."""

from itertools import pairwise

from h_half import Q, coeff, matrix, polynomials, positive, scale, x, y

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

LOW = [
    (80, 1850),
    (130, 1780),
    (200, 1700),
    (310, 1627),
    (400, 1610),
    (500, 1587),
    (600, 1553),
    (700, 1517),
    (800, 1488),
    (2000, 1480),
    (5000, 1630),
    (7000, 1810),
    (10000, 1890),
]
HIGH = [(80, 2013), (90, 2013), (120, 2050), (160, 2086), (210, 2150), (250, 2190)]


def line(pts, d):
    for (a, b), (c, e) in pairwise(pts):
        if a <= d <= c:
            return Q(b * (c - d) + e * (d - a), c - a)
    raise ValueError(d)


def cover(polys):
    D, B, H, G, V, W, M, L, P, _ = polys
    assert all(t(1, 2) for t in [G, V, W, M, L, P])

    def edge(poly, P, R):
        a, b = P
        c, e = R
        x0 = (a + (c - a) * x) / 1000
        y0 = (b + (e - b) * x) / 1000
        A = coeff(poly.compose(x0, y0))

        def test(a0=0, b0=scale, dep=0):
            if positive(A, (a0, b0, 0, 0)):
                return True
            if dep >= 8:
                return False
            z = (a0 + b0) // 2
            return test(a0, z, dep + 1) and test(z, b0, dep + 1)

        assert test(), (P, R)

    arcs = [
        (D, [(250, 2190), (250, 2320), (10000, 2320), (10000, 1890)]),
        (B, [*reversed(HIGH), *LOW[:9]]),
        (H, LOW[8:]),
    ]
    for f, pts in arcs:
        for P, R in pairwise(pts):
            edge(f, P, R)
    print("edges pass")
    n = 0
    cuts = sorted({a for a, b in LOW + HIGH})
    for a, c in pairwise(cuts):
        b, e = [line(LOW, j) for j in (a, c)]
        B0, E0 = [line(HIGH, j) if a < 250 else Q(2320) for j in (a, c)]
        assert b < B0 and e < E0
        lo = b + (e - b) * x
        hi = B0 + (E0 - B0) * x
        grid = ((a + (c - a) * x) / 1000, (lo + (hi - lo) * y) / 1000)
        m = [coeff(ff.compose(*grid)) for ff in [G, V, -D, -B, -H]]

        def verify(a, b, c, d, dep=0, m=m, grid=grid):
            if all(positive(t, (a, b, c, d)) for t in m[:2]) and any(
                positive(t, (a, b, c, d)) for t in m[2:]
            ):
                return 1
            if dep >= 10:
                raise AssertionError((grid, (a, b, c, d)))
            x0 = (a + b) // 2
            y0 = (c + d) // 2
            return sum(
                verify(a0, b0, c0, d0, dep + 1)
                for a0, b0 in [(a, x0), (x0, b)]
                for c0, d0 in [(c, y0), (y0, d)]
            )

        q = verify(0, scale, 0, scale)
        n += q
    assert n == 38
    print("Positive minors and at least one strict sign on", n, "closed cells.")


if __name__ == "__main__":
    cover(polynomials(matrix()))
