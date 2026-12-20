"""Exact boundary checks for the H quadrant with negative last coordinate."""

from math import comb

import sympy as sp
from h_half import d, matrix, polynomials, r

if not __debug__:
    raise RuntimeError("Enable assertions.")

Q = sp.Rational
t, z = sp.symbols("t z")


def sym(poly):
    return sp.Poly.from_dict(
        {tuple(map(int, mon)): Q(str(c)) for mon, c in poly.terms()}, d, r
    ).as_expr()


def init():
    global D, B, H, G, V, W, F0, F1, F2, D0
    polys = polynomials(matrix())
    assert all(polys)
    D, B, H, G, V, W = map(sym, polys[:6])
    F0 = (3 * d + 4) * r - 2 * d
    F1 = (3 * d**2 + 16 * d + 16) * r - 4 * d**2 + 8 * d - 32
    F2 = sp.cancel(2**19 * G / (F0**3 * F1))
    D0 = sp.cancel(2**25 * D / (F0**2 * F2))
    assert sp.Poly(F2, d, r).degree_list() == (3, 4)
    assert sp.Poly(D0, d, r).degree_list() == (3, 4)
    assert sp.expand(G - F0**3 * F1 * F2 / 2**19) == 0
    assert sp.expand(D - F0**2 * F2 * D0 / 2**25) == 0
    assert sp.expand(F2.subs({r: t + 2, d: 0}) - 64 * t**2 * (t**2 - t - 10)) == 0


def top(f):
    return f.subs(r, t + 2)


def pos(q, v, a, b):
    obj = sp.Poly(q, v)
    assert obj.eval(a) > 0 and obj.eval(b) > 0
    assert obj.count_roots(a, b) == 0


def absent(q, v, a, b):
    obj = sp.Poly(q, v)
    assert obj.eval(a) and obj.eval(b)
    assert not obj.intervals(inf=a, sup=b)


def rect(q, x, y, box):
    """Positive coefficients after the two fractional linear substitutions."""
    a, b, c, e = box
    pol = sp.Poly(q, x, y)
    m, n = pol.degree_list()

    def vectors(k, low, high):
        return sp.Matrix(
            k + 1,
            k + 1,
            lambda i, s: sum(
                comb(i, j) * low ** (i - j) * high**j * comb(k - i, s - j)
                for j in range(max(0, s + i - k), min(i, s) + 1)
            ),
        )

    vx, vy = vectors(m, a, b), vectors(n, c, e)
    coeff = sp.zeros(m + 1, n + 1)
    for (i, j), cc in pol.terms():
        coeff[i, j] = cc
    return min(vx.T * coeff * vy) > 0


def good(q, x, y, box, k=0):
    if rect(q, x, y, box):
        return
    assert k < 8, (box, q)
    a, b, c, e = box
    if k % 2 == 0:
        sub = [(a, (a + b) / 2, c, e), ((a + b) / 2, b, c, e)]
    else:
        sub = [(a, b, c, (c + e) / 2), (a, b, (c + e) / 2, e)]
    for box1 in sub:
        good(q, x, y, box1, k + 1)


def graph():
    for i in (1, 2, 3):
        pos(sp.Poly(top(F2), d).nth(i), t, 0, 3)
    pos(top(F2).subs(d, Q(1, 2)), t, 0, 3)
    pos(sp.cancel(top(F2).subs(d, t**2) / t**2), t, 0, 3)
    pos(-sp.cancel(top(F2).subs(d, t**2 / 2) / t**2), t, 0, Q(1, 10))
    for obj in [F0, F1, -W]:
        assert all(c > 0 for c in sp.Poly(top(obj), t, d).coeffs())
    good(sp.cancel(top(D0).subs(d, z * t**2) / t), t, z, (Q(0), Q(2, 5), Q(0), Q(1)))
    good(top(D0), t, d, (Q(2, 5), Q(3), Q(0), Q(1, 2)))
    good(
        -sp.cancel(top(B).subs(d, z * t**2) / t**5),
        t,
        z,
        (Q(0), Q(1, 10), Q(1, 2), Q(1)),
    )
    absent(sp.resultant(F2, B, d), r, Q(21, 10), 5)
    for f in [V, H]:
        pos(-f.subs(r, 5), d, 0, Q(1, 2))
    limits = [
        (F2, 2, 128 * (6 * z - 5)),
        (D0, 1, 512),
        (F1, 1, 16),
        (F0, 0, 8),
        (B, 5, -(10 * z**2 + 75 * z - 1) / 8),
        (V, 6, (24 * z**3 + 54 * z**2 + 55 * z - 7) / 8),
        (H, 3, -2 * (2 * z + 3) / 3),
    ]
    for f, j, ans in limits:
        u = sp.Poly(top(f).subs(d, z * t**2), t)
        assert all(not u.nth(i) for i in range(j))
        assert not sp.expand(u.nth(j) - ans)
    print("Graph and small corner passed.")


def side():
    def axis(f):
        return top(f).subs(d, 0)

    low, high = Q(285, 100), Q(291, 100)
    pos(-sp.cancel(axis(H) / t**3), t, 0, 3)
    pos(sp.cancel(axis(B) / t**5), t, 0, low)
    pos(-axis(V), t, high, 3)
    M = axis(F0) ** 3 * axis(F2) ** 2 * axis(D0) ** 3 / 2**56
    pos(M + 5 * axis(F1) * axis(V) * axis(H), t, low, high)
    pos(4 * M - 25 * axis(B) ** 2 * axis(F1), t, low, high)
    print("Left boundary exception enclosed.")


def patch():
    box = (Q(5, 100), Q(14, 100), Q(107, 100), Q(14, 10))
    for g in [F0, -F1, -F2, -D0, W]:
        good(g, d, r, box)
    poly = [(5, 125), (5, 140), (9, 130), (14, 107)]
    for i, ((a, b), (c, e)) in enumerate(zip(poly, poly[1:] + poly[:1])):

        def edge(f, a=a, b=b, c=c, e=e):
            return sp.Poly(
                f.subs({d: (a + (c - a) * t) / 100, r: (b + (e - b) * t) / 100}), t
            )

        M = -(edge(F0) ** 3) * edge(F2) ** 2 * edge(D0) ** 3 / 2**56
        if i == 0:
            pos(5 * edge(F1) * edge(V) * edge(H) - M, t, 0, 1)
        if i == 1:
            pos(edge(B), t, 0, 1)
        if i == 2:
            pos(edge(V) * edge(H), t, 0, 1)
        if i == 3:
            pos(-edge(B), t, 0, 1)
            pos(-25 * edge(F1) * edge(B) ** 2 - 4 * M, t, 0, 1)
    print("Miranda patch passed.")


def axis0():
    a, b, c, e = Q(2, 5), Q(9), Q(188, 100), Q(225, 100)
    pos(-D0.subs(r, c), d, a, b)
    pos(D0.subs(r, e), d, a, b)
    for q in [F0, F1, F2, V, sp.diff(D0, r)]:
        good(q, d, r, (a, b, c, e))
    absent(sp.resultant(D0, W, r), d, a, b)
    for x, lo, hi, fb, fh in [(a, 2210, 2211, 1, -1), (b, 1893, 1894, -1, 1)]:
        l, u = Q(lo, 1000), Q(hi, 1000)
        assert D0.subs({d: x, r: l}) < 0 < D0.subs({d: x, r: u})
        for f, s in ((B, fb), (H, fh)):
            pos(s * f.subs(d, x), r, l, u)
    absent(sp.resultant(D0, B, r), d, Q(1, 2), b)
    absent(sp.resultant(D0, H, r), d, a, Q(1, 2))
    print("D=0 patch passed.")


if __name__ == "__main__":
    init()
    graph()
    side()
    patch()
    axis0()
