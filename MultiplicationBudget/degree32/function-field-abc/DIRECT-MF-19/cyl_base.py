"""Exact checks for CYL-BASE.md, using the historical A normalization."""

from functools import lru_cache
from itertools import pairwise

import sympy as sp
from flint import fmpq as Q
from radial_six import center, upstream

if not __debug__:
    raise RuntimeError("Enable assertions.")

R = sp.Rational
u, z, y, x, L = sp.symbols("u z y x L")


def cuts(poly, boxes, bounds=None):
    obj = sp.Poly(poly, z)
    inter = obj.intervals(eps=R(1, 10**9))
    if bounds is not None:
        a, b = bounds
        assert obj.eval(a) and obj.eval(b)
        inter = [(pair, k) for pair, k in inter if pair[0] < b and pair[1] > a]
        assert all(a < pair[0] <= pair[1] < b for pair, _ in inter)
    assert len(inter) == len(boxes), (inter, boxes)
    for ((l, r), m), (A, B) in zip(inter, boxes):
        assert m == 1 and R(A) < l <= r < R(B), ((l, r), m, A, B)


def vals(poly, t):
    a, b = t
    v = w = 0
    for c in sp.Poly(poly, u).all_coeffs():
        tmp = [i * j + c for i in (v, w) for j in (a, b)]
        v, w = min(tmp), max(tmp)
    return v, w


@lru_cache(None)
def real(poly):
    rr = sp.Poly(poly, u).intervals(eps=R(1, 10**18))
    assert all(k == 1 for _, k in rr)
    return [pair for pair, _ in rr]


def sign_at(poly, t):
    a, b = vals(poly, t)
    assert a * b > 0, (poly, t, a, b)
    return 1 if a > 0 else -1


def constants(idx):
    A = center()
    arg = A | {i: Q(1) for i in range(22, 35)}
    H, _, _, _, _, B, M, D, _ = idx.setup(arg)
    assert H == -1 and idx.idx(B, 1) == 0 and B[0] < 0
    assert idx.idx(D, 1) == 2 and D[0] > 0
    assert idx.z9(arg)[0] == -1 and idx.others(arg, H)[2] == 1
    sqrt = [Q(1), Q(0)]
    for k in range(2, 10):
        sqrt.append((arg[23 - k] - sum(sqrt[i] * sqrt[k - i] for i in range(1, k))) / 2)
    assert sqrt[9] == Q(243, 16384)
    assert Q(972, 715) > (Q(9, 10) * Q(16, 15)) ** 9
    assert idx.lcalc(A) == -5
    assert (
        idx.ray.signed(
            [Q(0)] * 3 + [A[i] for i in range(10, 22)],
            idx.pp,
            idx.dd,
            idx.bb,
            idx.qq,
            51,
        )[-1]
        == -5
    )
    assert all(p.gcd(p.derivative()).degree() == 0 for p in (B, D))
    P = M
    for k in (1, 2, 3):
        P = P.derivative() * B - k * P * B.derivative()
    assert P.degree() == 24 and P[0] > 0 and idx.idx(P, 1) == 0
    assert M[0] == 0 and -M[1] / B[0] > Q(41, 10)
    R0 = 4 * (M[2] * B[0] - M[1] * B[1]) / B[0] ** 2
    assert R0 == Q(257, 1024)

    # Directly certify the upper height from the positive stationary point.
    def spoly(p):
        return sum(R(str(c)) * u**j for j, c in enumerate(p.coeffs()))

    pd = real(spoly(D))[1]
    assert R(391, 100) < pd[0] <= pd[1] < R(392, 100)
    assert sign_at(spoly(M) + R(173, 50) * u * spoly(B), pd) < 0
    print("B, D, Z', J*, h9(0), chi, and both computations of L51 passed.")


def normalize(idx):
    v = idx.x
    N, M = idx.N, idx.M
    # Check the actual cleared quintic and sextic, not only their affine tails.
    for f, k in [(N, 5), (M, 7)]:
        assert f.is_polynomial()
        assert not sp.expand(
            f.subs({v: L * v, **{j: L * j for j in idx.names[30:35]}}) - L**k * f
        )
    p = idx.names
    Y = p[20]
    subs = {p[34]: 1, p[30]: x, p[32]: z, p[33]: y}
    n, m = (f.subs(subs).subs(v, u).expand() for f in (N, M))
    assert n.coeff(u, 0) == 125 * y and m.coeff(u, 0) == 625
    assert not m.has(x, y)
    assert n.diff(x) == sp.expand(12 * u * (5 + 2 * Y * u) ** 2)
    assert (
        sp.expand(
            n.diff(y) + 3 * Y * n.diff(x) / 4 - (5 - Y * u) * (5 + 2 * Y * u) ** 2
        )
        == 0
    )
    assert [sp.degree(m.coeff(u, i), z) for i in range(7)] == [0, 0, 3, 3, 3, 1, 1]
    assert sp.expand(m.coeff(z, 3).coeff(u, 2) + 1440) == 0
    assert sp.degree(n.coeff(u, 1), z) == 2
    assert n.coeff(u, 1).coeff(z, 2) == -60
    for f, orders in [(m, (3, 3, 1)), (n, (2, 2))]:
        z0 = 5 * p[18] / (2 * Y) - p[21]
        for j, k in enumerate(orders):
            at = sp.cancel(f.diff(u, j).subs(u, -5 / (2 * Y)))
            for i in range(k):
                assert sp.cancel(at.diff(z, i).subs(z, z0)) == 0
    A = {p[j]: R(str(val)) for j, val in center().items()}
    m = m.subs(A).expand()
    assert m.diff(u, 3).subs({z: R(15, 8), u: -R(5, 2)})
    assert m.subs(u, 1).coeff(z, 3) < 0
    n = n.subs(A).subs(x, L + R(3, 4) * y + A[p[19]]).expand()
    print("Normalization, slope, infinity pivots, and the triple collision checked.")
    return m, n


def discriminant(m):
    disc = sp.discriminant(m, u)
    a = 8 * z - 15
    q, r = sp.div(disc, a**6, z)
    assert not r and sp.degree(q, z) == 19 and q.subs(z, R(15, 8))
    cuts(
        q,
        [
            ("-6.621", "-6.620"),
            ("-.323", "-.322"),
            ("-.270", "-.269"),
            ("5.488", "5.489"),
            ("5.886", "5.887"),
        ],
    )
    cuts(m.coeff(u, 6), [("-.157", "-.156")])
    for val, pat in zip(
        ["-7", "-6", "-.3", "-.25", "0", "2", "5.5", "6"],
        ["", "--", "----", "--", "-+", "-+", "---+", "-+"],
    ):
        signature = "".join("+" if a > 0 else "-" for a, b in real(m.subs(z, R(val))))
        assert signature == pat
    print("All six bins, leading coefficient and sign charts checked.")
    return disc


def order(m, n, zz, yy):
    f = m.subs(z, R(zz))
    g = n.subs({z: R(zz), y: R(yy)})
    ranges = []
    for i, t in enumerate(real(f)):
        a, b = vals(g.diff(L), t)
        assert a * b > 0
        p = [-i / j for i in vals(g.subs(L, 0), t) for j in (a, b)]
        ranges.append((min(p), max(p), i + 1))
    ranges.sort()
    assert all(a[1] < b[0] for a, b in pairwise(ranges))
    return "".join(str(item[-1]) for item in ranges)


def threshold(m, n, disc):
    def collisions(yy):
        norm = sp.resultant(m, n.subs(y, yy), u)
        V = sp.cancel(sp.discriminant(norm, L) / disc)
        den = sp.fraction(V)[1]
        assert not den.has(z)
        p = sp.Poly(sp.cancel(V / (8 * z - 15) ** 54), z)
        assert p.sqf_part().degree() * 2 == p.degree()
        out = p.sqf_part().as_expr()
        assert p.monic() == sp.Poly(out**2, z).monic()
        return out

    h = collisions(0)
    cuts(h, [("-1.141", "-1.140")], (-7, R(27, 100)))
    cuts(h, [("5.8589", "5.8590"), ("5.8832", "5.8833")], (R(54, 10), 6))
    cuts(collisions(-60), [], (-R(33, 100), -R(26, 100)))
    for val, sg in zip(
        ["-6", "-1", "-.3", "-.2", "0", "5.5", "5.87", "5.885"],
        ["12", "12", "1234", "12", "21", "1432", "4132", "4312"],
    ):
        assert order(m, n, val, 0) == sg
    assert order(m, n, "-.3", -60) == "1243"
    print(
        "Three root orders near the positive four-root interval and negative cuts checked."
    )


def separators(m, n):
    P = n.subs({L: R(41, 10), y: 0})
    Q = n.subs({L: z + R(7, 2), y: 0})
    T = n.subs({L: z * z / 5 + 6, y: -R(9, 10)})
    W = sp.resultant(m, P, u)
    a, b = sp.div(W, (8 * z - 15) ** 6, z)
    assert not b and a.subs(z, R(15, 8))
    cuts(a, [("2.725", "2.726")], (R(24, 100), R(515, 100)))
    for t in [1, 2, 3]:
        shape = real(m.subs(z, t))
        assert sign_at(P.subs(z, t), shape[0]) < 0
    cuts(sp.resultant(m, Q, u), [("5.641", "5.642")], (R(515, 100), 10))
    cuts(sp.resultant(m, T, u), [], (R(515, 100), 10))
    for k in ("5.2", "5.5", "5.8", "6.2"):
        t = R(k)
        shape = real(m.subs(z, t))
        assert sign_at(Q.subs(z, t), shape[-1]) < 0
        assert all(sign_at(T.subs(z, t), q) < 0 for q in shape)
    cuts(m.subs(u, 1), [], (R(515, 100), 10))
    start = real(m.subs(z, R("5.2")))[-1]
    assert start[1] < 1
    for label in [m.subs(u, 1), sp.resultant(m, Q, u), sp.resultant(m, T, u)]:
        coeffs = sp.Poly(sp.expand(label.subs(z, z + 10)), z)
        assert coeffs.count_roots(0, sp.oo) == 0
    print("Three comparison levels and the positive-root bound checked.")


if __name__ == "__main__":
    source = upstream()
    constants(source)
    m, n = normalize(source)
    discr = discriminant(m)
    threshold(m, n, discr)
    separators(m, n)
