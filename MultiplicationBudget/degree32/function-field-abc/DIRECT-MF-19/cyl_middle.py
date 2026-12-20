"""Exact m / n checks for CYL-MIDDLE.md, with the pinned upstream coefficients."""

from itertools import pairwise
from math import comb

import sympy as sp
from flint import fmpq as Q
from flint import fmpq_poly as P
from radial_six import center, upstream

if not __debug__:
    raise RuntimeError("Enable assertions.")

u, z, y, xi, t = sp.symbols("u z Y xi t")
p = P([0, 1])
q = sp.Rational


def poly(expr, var=u):
    return P([Q(str(a)) for a in reversed(sp.Poly(expr, var).all_coeffs())])


def signs(seq, v):
    s = [h.leading_coefficient() if v is None else h(v) for h in seq]
    s = [w for w in s if w]
    return sum(a * b < 0 for a, b in pairwise(s))


def count(f, left, right):
    assert f(left) and (right is None or f(right))
    if f.degree() == 0:
        return 0
    seq = [f, f.derivative()]
    while True:
        r = -(seq[-2] % seq[-1])
        if not r:
            break
        seq.append(r)
    return signs(seq, left) - signs(seq, right)


def positive(f, left, right=None):
    assert f(left) > 0 and not count(f, left, right)


def shape():
    s = [Q(0)] * 15 + [Q(0), Q(1)]
    for j, a in center().items():
        s[j - 7] = a
    H = s[13] * s[14] - 4 * s[11] / 3
    assert H == -1

    def row(n):
        # p^3 res(S/e^n). The term with j=4 for n=1 uses S15=0.
        return sum(
            s[k]
            * (-1) ** (i + j)
            * comb(n + i + j - 1, n - 1)
            * comb(i + j, i)
            * ((s[14] - p) / 4) ** i
            * ((s[13] * p - H) / 4) ** j
            * p ** (3 - j)
            for k in range(3, 17)
            for j in range(4)
            for i in range(7)
            if 2 * i + 3 * j == k + 1 - 4 * n
        )

    b, m = row(2), row(1)
    d = p * b.derivative() - 3 * b
    positive(-b, 0)
    l = m.derivative() * b - m * b.derivative()
    w = l.derivative() * b - 2 * l * b.derivative()
    assert (b.degree(), m.degree(), l.degree(), w.degree()) == (6, 8, 13, 18)
    positive(-w, 0)
    assert -m(0) / b(0) > Q(41, 10)
    # B<0. Check the bounds for xi at a local maximum of Phi.
    for z0, y0, j in [(Q(26, 5), Q(57, 25), Q(28, 5)), (Q(27, 5), Q(10), Q(381, 50))]:
        positive(p * m - b * (z0 * p**2 / 4 + y0 / 4 - j * p), 0, 8)
    f = p**2 * w + p * l * b - m * b**2 - Q(381, 50) * b**3
    assert f.degree() == 20
    positive(-f, 8)

    lo, hi = Q(391, 100), Q(392, 100)
    assert count(d, 0, None) == 1 and d(lo) > 0 > d(hi)
    positive(-m - Q(173, 50) * b, lo, hi)  # -M/B < 3.46
    assert hi / 4 == Q(49, 50) and Q(1, 4) / lo < Q(8, 125)
    print("Flag, stationary root and xi bounds checked.")


def moments():
    s, A, B, C = sp.symbols("s A B C")
    v, w, k = sp.symbols("v w k")
    mu = q(16, 15)
    n2 = 9 * mu**2 + v
    n3 = 9 * mu**3 + 3 * mu * v + w
    n4 = 9 * mu**4 + 6 * mu**2 * v + 4 * mu * w + k
    e1 = q(48, 5)
    e2 = (e1**2 - n2) / 2
    e3 = (e1**3 - 3 * e1 * n2 + 2 * n3) / 6
    e4 = (e1**4 - 6 * e1**2 * n2 + 3 * n2**2 + 8 * e1 * n3 - 6 * n4) / 24
    zz = q(101, 105) - q(65, 1344) * v
    X = (
        q(2008331, 2480625)
        - q(127283, 1058400) * v
        + q(299, 56448) * v**2
        + q(1573, 30240) * w
        - q(143, 7168) * k
    )
    assert not sp.expand(e2 * 65 / (48 * 14) - 3 - zz)
    # Recover both J10 Vieta expressions (Y=s, x-coordinate xi).
    z0 = zz * s**2 + 13 * A / 14
    xi0 = X * s**4 - C / 10 - B * s / 12 + 8 * A**2 / 245 + A * zz * s**2 / 28
    val = (
        120 * xi0
        + 12 * C
        + 10 * B * s
        + 207 * A**2
        + 1560 * A * s**2
        - 450 * A * z0
        - 1480 * s**4
        - 1680 * s**2 * z0
        + 240 * z0**2
    )
    assert not sp.expand((e4 - q(40, 9) * e3) * s**4 - q(224, 2145) * val)

    # A small Y is impossible in the middle band.
    a, b = q(1573, 30240), q(143, 7168)
    vmax = q(1344, 65) * (q(101, 105) - q(27, 5) / s**2)
    base = X.subs({w: 0, k: 0}) - (a * mu + b * mu**2) * v
    assert vmax.subs(s, q(13, 5)) < 4 and 2 * a - 4 * b > 0
    assert base.diff(v).subs(v, 4) < 0
    lower = sp.cancel(base.subs(v, vmax) * s**4)
    upper = (
        q(173, 50) + q(49, 50) * q(589, 100) + q(8, 125) * s - q(16937, 10240) + s / 12
    )
    positive(poly(sp.cancel(lower - upper), s), Q(23, 10), Q(13, 5))
    print("Nine-root central moment identities and Y>2.6 checked.")


def rows(idx):
    S = idx.names[7:22]
    X = xi + q(3, 4) * (S[14] * z - S[13] * y - S[14] ** 2) + S[12]
    sub = {idx.names[34]: 1, idx.names[33]: -y, idx.names[32]: z, idx.names[30]: X}
    n, m = [sp.expand(sp.fraction(f)[0].subs(sub)) for f in (idx.N, idx.M)]
    assert not sp.expand(n.diff(y) - (S[13] * u - 5) * (2 * S[13] * u + 5) ** 2)
    assert not sp.expand(n.diff(xi) - 12 * u * (2 * S[13] * u + 5) ** 2)
    assert not m.has(y, xi)
    lc = n.coeff(u, 5)
    assert not lc.has(z, y, xi)
    assert n.coeff(z, 2) == 12 * S[13] ** 2 * u**3 - 30 * S[13] * u**2 - 60 * u
    assert m.coeff(z, 3) == -432 * S[13] ** 2 * u**4 - 1440 * S[13] * u**3 - 1440 * u**2
    assert not sp.expand(m.coeff(u, 6).coeff(z, 1) + 36 * lc)
    assert m.coeff(u, 0) == 625
    assert all(
        (0 <= i <= 6 and j == 0)
        or (2 <= i <= 6 and j == 1)
        or (2 <= i <= 4 and j in (2, 3))
        for i, j in sp.Poly(m, u, z).monoms()
    )
    assert all(
        (0 <= i <= 5 and j == 0) or (1 <= i <= 3 and j in (1, 2))
        for i, j in sp.Poly(n, u, z).monoms()
    )
    sub = {idx.names[j]: q(str(v)) for j, v in center().items()}
    assert lc.subs(sub) == q(3995, 64)
    return m.subs(sub), n.subs(sub)


def sign_tests(m, n):
    # Fixed endpoints and interior sample for the moving pair of negative roots.
    a, b, c = Q(5, 2), Q(27, 5), Q(589, 100)
    for w in (q(-12, 5), 1):
        f = poly(m.subs(u, w), z)
        assert f.degree() == 3
        positive(-f, a)
    positive(-poly(m.subs(u, q(1, 5)), z), b, c)
    positive(poly(m.subs(u, -q(1, 2)), z), b, Q(111, 20))
    positive(-poly(m.subs(u, -q(1, 5)), z), Q(111, 20), c)
    assert m.subs({z: q(11, 2), u: -q(1, 5)}) < 0
    assert m.subs({z: q(11, 2), u: -q(1, 2)}) > 0

    def res(k, var):
        return poly(sp.resultant(m.subs(z, t**2) if var == t else m, k, u), var)

    low = n.subs({z: t**2, y: t, xi: q(41, 10)})
    mid = n.subs({z: t**2, y: t, xi: q(28, 5)})
    upper = q(173, 50) + q(49, 50) * z + q(8, 125) * y
    high = n.subs(xi, upper).subs({z: t**2, y: t})
    l, j, h = [res(k, t) for k in (low, mid, high)]
    assert l.degree() == j.degree() == h.degree() == 36
    assert not count(l, Q(158, 100), Q(229, 100))
    assert not count(j, Q(228, 100), Q(232385, 100000))
    assert not count(j, Q(235, 100), None)
    assert not count(h, Q(189, 100), Q(233, 100))
    assert not count(h, Q(242, 100), None)
    assert Q(158, 100) ** 2 < a and Q(229, 100) ** 2 > Q(26, 5)
    assert Q(228, 100) ** 2 < Q(26, 5) and Q(232385, 100000) ** 2 > b
    assert Q(235, 100) ** 2 < Q(111, 20)
    assert Q(189, 100) ** 2 < Q(18, 5) and Q(233, 100) ** 2 > b
    assert Q(242, 100) ** 2 < c

    def anchor(k, t0, A, B):
        f = poly(m.subs(z, t0**2))
        assert f(A) * f(B) < 0
        positive(-poly(k.subs(t, t0)), A, B)

    anchor(low, 2, -2, Q(-19, 10))
    anchor(mid, q(23, 10), Q(-16, 10), Q(-15, 10))
    anchor(mid, q(12, 5), Q(-11, 100), 0)
    anchor(mid, 3, Q(-5, 100), 0)
    anchor(high, 2, 0, Q(6, 10))
    anchor(high, 3, 0, Q(5, 100))

    # The positive root also passes in the middle band itself.
    n0 = sp.expand(n.subs({y: q(23, 10), xi: 10}))
    cap = [-280, -500, 510, 1200, 500, 70]
    for i in range(6):
        positive(poly(cap[i] - n0.coeff(u, i), z), b, c)
    assert cap[0] + sum(Q(cap[i], 5**i) for i in range(2, 6)) < 0

    # Compare the two roots in (-1/2,0) when both occur.
    threshold = -n.subs(xi, 0) / n.diff(xi)
    num = sp.cancel(-6144 * u**2 * (2 * u + 5) ** 3 * threshold.diff(u) / 5)
    tail = sp.cancel(
        (
            num
            - 512 * y * (2 * u + 5) ** 3
            - 9216 * u**2 * (1 + 2 * u) * z * (z - q(15, 4))
        )
        / u**2
    )
    assert not tail.has(y, z)
    positive(poly(tail), Q(-1, 2), 0)

    # Two additional cuts for Y.
    cap_y = q(83, 10) - 8 * (z - q(5, 2)) + q(19, 10) * (z - q(5, 2)) ** 2
    nm = n.subs(xi, upper).subs(y, cap_y)
    assert not count(res(nm, z), a, Q(18, 5))
    fw = poly(m.subs(z, q(5, 2)))
    right = Q(976, 1000)
    assert fw(0) * fw(right) < 0
    positive(-poly(nm.subs(z, q(5, 2))), 0, right)
    nm = n.subs({y: 10, xi: q(381, 50)})
    assert not count(res(nm, z), b, c)
    for z0 in (q(27, 5), q(11, 2), q(589, 100)):
        positive(-poly(nm.subs(z, z0)), Q(-12, 5), 0)
    print("All comparison resultants, sample signs and extra Y cutoffs checked.")


if __name__ == "__main__":
    shape()
    moments()
    sign_tests(*rows(upstream()))
