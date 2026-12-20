"""Coefficient and pole checks for FIVE-GUARDS.md. Run with -B."""

from functools import lru_cache

import sympy as sp
from flint import fmpq
from tilted_ten import K, S, a, b, root
from tilted_ten import v as scale

if not __debug__:
    raise RuntimeError("Assertions required.")


def labels():
    # Coefficient of 1/sqrt(D S* - v T^5 R*) through order ten.
    zero = K[0] * 0
    inv = [K[0]]
    for i in range(1, 11):
        inv.append(-sum((K[j] * inv[i - j] for j in range(1, i + 1)), zero))
    D = [K[0], zero, a, b, K[0].context().gen(2)]
    for j in range(11):
        for i in (11, 12, 13, 15):
            l = j + i - 15
            x = sum((D[r] * inv[l - r] for r in range(min(l, 4) + 1)), zero)
            y = scale * inv[l] if l >= 0 else zero
            assert 2 * K[i].derivative(17 - j) == x
            assert -2 * K[i].derivative(28 - j) == y
            if j == 1:
                assert not x and not y
    assert all(not f.derivative(i) for f in (K[11], K[13]) for i in (14, 17, 25, 28))
    # Coordinates X=S4/2, Y=-R8/2, Z=S1/2, T=-R5/2.
    got = [
        [s * 2 * f.derivative(i) for i, s in zip((14, 25, 17, 28), (1, -1, 1, -1))]
        for f in (K[12], K[15] + (S[3] - b) * K[12] / 2)
    ]
    assert got == [[1, scale, 0, 0], [0, -scale * b, 1, scale]]
    # At fixed B compare two points over v=0.
    f, g, h = (K[i].subs({3: 0}) for i in (11, 12, 13))
    assert f.derivative(13) == h.derivative(15) == fmpq(1, 2)
    assert not f.derivative(15) and not g.derivative(13) and not g.derivative(15)
    assert not h.derivative(13).derivative(2)
    assert not f.derivative(12) and h.derivative(12) == (b - S[3]) / 4
    assert g.derivative(12).derivative(0) == fmpq(1, 4)
    assert not g.derivative(12).derivative(2)
    assert not any(pp.derivative(10).derivative(2) for pp in (f, h))
    assert g.derivative(10).derivative(2) == fmpq(1, 4)
    print("Four free low coordinates and separation at v=0 checked.")


def finite_and_infinite():
    X, Z = sp.symbols("X Z")

    def head(k, weight, denominator):
        row = K[k].subs({"s3": 1, "B": fmpq(1, denominator), "R15": 1})
        h = max(m[0] + 2 * m[2] + weight * m[3] for m in row.monoms())
        out = 0
        for m, value in row.to_dict().items():
            if m[0] + 2 * m[2] + weight * m[3] == h:
                assert sum(m) == m[0] + m[2] + m[3]
                out += sp.Rational(str(value)) * X ** m[0] * Z ** m[2]
        return out

    for k, ans in ((3, sp.Rational(1, 49152)), (5, sp.Rational(19, 4096000))):
        F, H = (head(j, 0, k).subs(X, 1) for j in (11, 13))
        assert sp.resultant(F, H, Z) == ans
        assert sp.degree(F, Z) == (1 if k == 3 else 2)
    args = list(K[11].context().gens())
    args[1] = S[3] / 3
    f, h = [K[i].compose(*args) for i in (11, 13)]
    assert f.degrees()[2] == 1 and f.derivative(2).derivative(9) == fmpq(1, 4)
    assert 8 * h.derivative(2).derivative(2) == (
        -a * S[3] - 3 * scale * K[5].context().gen(18) + S[2] * S[3] - S[5]
    )
    assert f.derivative(13) == fmpq(1, 2)
    assert not f.derivative(2).derivative(13) and not h.derivative(2).derivative(
        2
    ).derivative(13)
    assert f.derivative(2).degrees()[0] == 2

    # Large v and B=y/5, normalized to tau=y=1.
    F, G, H, I = [head(j, 1, 5) for j in (11, 12, 13, 15)]
    D = 19 * X**3 + 410 * X**2 + 3525 * X + 11250
    assert sp.factor(sp.resultant(F, H, Z) + X**6 * (X + 10) * D / 163840000) == 0
    assert not sp.gcd(D, D.diff(X)).has(X)
    assert not sp.gcd(D, sp.resultant(F, G, Z)).has(X)
    assert all(not f.subs({X: -10, Z: 25}) for f in (F, G, H, I))
    assert sp.Matrix([F, H]).jacobian([X, Z]).det().subs({X: -10, Z: 25})
    print("Fixed B: finite directions and infinity factors checked.")


def large_v():
    # Small a scale: v=m^3/R14, a=m X, c4=m^2 Z.
    X, Z = sp.symbols("X Z")

    def front(index, weight):
        terms = K[index].to_dict()
        deg = lambda m: m[0] + 2 * m[2] + 3 * m[3]
        assert max(map(deg, terms)) == weight
        out = 0
        for m, coeff in terms.items():
            if deg(m) != weight:
                continue
            assert sum(m) == m[0] + m[2] + m[3] + m[18] + m[19]
            assert m[18] == (3 if index == 15 else 1)
            if index != 15:
                assert m[19] == m[3] - 1
            out += sp.Rational(str(coeff)) * X ** m[0] * Z ** m[2]
        return sp.expand(out)

    f = front(11, 6)
    h = front(13, 7)
    assert front(15, 9) == -sp.S(1) / 16
    assert max(m[0] + 2 * m[2] + 3 * m[3] for m in K[12].monoms()) == 7
    r = 5 * X**6 + 32 * X**3 - 16
    assert not sp.gcd(r, r.diff(X)).has(X)
    assert sp.expand(f - 5 * X**3 / 32 + 3 * X * Z / 8 + sp.S(1) / 4) == 0
    quotient = sp.factor(sp.resultant(f, h, Z) / r)
    assert quotient.is_Rational and quotient != 0

    # Cusp at B=1/5, y=tau=1. Write u=1/v and solve F,H for
    # X=a/v, Z=c4/v^2 to order 3 in u, retaining all nuisance labels.
    ctx = K[11].context()
    zero = ctx.constant(0)
    one = ctx.constant(1)

    def series_row(i, weight):
        out = {}
        for m, coeff in (
            K[i].subs({"s3": 1, "B": fmpq(1, 5), "R15": 1}).to_dict().items()
        ):
            j = weight - m[0] - 2 * m[2] - m[3]
            assert j >= 0
            if j <= 3:
                e = (m[0], j, m[2], 0, *m[4:])
                out[e] = coeff + out.get(e, 0)
        return ctx.from_dict(out)

    F, G, H, I = [series_row(i, w) for i, w in zip((11, 12, 13, 15), (4, 6, 5, 6))]
    vals = [[-10 * one] + [zero] * 3, [25 * one] + [zero] * 3]

    def row(poly):
        @lru_cache(None)
        def power(i, j, k):
            if i == j == 0:
                return one if k == 0 else zero
            ind = 0 if i else 1
            return sum(
                (
                    vals[ind][l] * power(i - 1 + ind, j - ind, k - l)
                    for l in range(k + 1)
                ),
                zero,
            )

        out = [zero] * 4
        for m, value in poly.to_dict().items():
            coeff = ctx.from_dict({(0, 0, 0, *m[3:]): value})
            for j in range(m[1], 4):
                out[j] += coeff * power(m[0], m[2], j - m[1])
        return out

    A, B, C, D = [row(pp.derivative(j))[0] for pp in (F, H) for j in (0, 2)]
    det = A * D - B * C
    assert det and det.total_degree() == 0
    for i in (1, 2, 3):
        f, h = row(F)[i], row(H)[i]
        vals[0][i] = (B * h - D * f) / det
        vals[1][i] = (C * f - A * h) / det
    assert row(F) == row(H) == [zero] * 4
    a9 = -2 * root(S[:10])[9].subs({"s3": 1})
    assert row(I) == [zero] * 3 + [a9 * 1000 / 16]
    assert row(G) == [zero] * 3 + [-a9 * 10000 / 16]
    print("Small-scale factors and all three orders at the cusp checked.")


def controls():
    m, n, p, s, d, c, y, v = sp.symbols("m n p theta d c y v", nonzero=True)
    # The common factor 1/sigma is suppressed.
    G = -(m + p / d) * v * ((m + 2 * p / d) * v - n)
    I = d * (m + p / d) * v * ((3 * m + 4 * p / d) * v - n) / 4
    J = (m * v + n) * v * (d * m + p) / 4
    assert not sp.cancel(I + d * G / 2 - J)
    quadratic = sp.Matrix([G.expand().coeff(v, 2), J.expand().coeff(v, 2)])
    assert sp.cancel(quadratic.jacobian((m, p)).det() - (m + p / d) ** 2) == 0
    velocity = m + p / c
    L = d * (3 * c * m / p + 4) / 4
    dg = G.diff(n) - v * velocity
    dj = J.diff(n) + v * velocity * (y - d) - v * velocity * (y - 3 * c / 4)
    assert not sp.cancel(dg - v * p * (1 / d - 1 / c)) and not sp.cancel(dj - L * dg)

    A = lambda z: s + 1 / z
    g = lambda z: -A(z) * (s + 2 / z)
    t = lambda z: z * s * A(z) / 4
    L = d * (3 * c * s + 4) / 4
    bc, bd = y - c, y - d
    S0, T0 = sp.symbols("S T")
    Q = g(d) * v**2 - g(c) * S0 * v + g(c) * T0
    P = t(d) * v**2 - (t(c) + (bc - bd) * g(c)) * S0 * v + t(c) * T0
    # Interpolate both corrected equations through the two anchor shapes.
    h, k = sp.symbols("h k")
    Y = -g(c) * S0 * h - A(c) * k
    W = -t(c) * S0 * h - c * A(c) * k / 4
    for z in (c, d):
        Gr = g(c) * T0 * h + v * Y + g(z) * v**2 * h + A(z) * v * k
        Jr = (
            t(c) * T0 * h
            + v * (W + (bc - y + z) * Y)
            + t(z) * v**2 * h
            + z * A(z) * v * k / 4
        )
        if z == c:
            assert not sp.cancel(Gr - g(c) * (v**2 - S0 * v + T0) * h)
            assert not sp.cancel(Jr - t(c) * (v**2 - S0 * v + T0) * h)
        else:
            assert not sp.cancel(Gr - Q * h - v * (A(d) - A(c)) * k)
            assert not sp.cancel(Jr - P * h - L * v * (A(d) - A(c)) * k)
    assert sp.cancel((P - L * Q).subs(v, 0) - T0 * (t(c) - L * g(c))) == 0
    assert (
        sp.cancel((d * A(d) - c * A(c)) / 4 - (bc - bd) * A(c) - L * (A(d) - A(c))) == 0
    )
    assert sp.cancel(g(c) * t(d) - g(d) * t(c))
    # Sensitivity of the linear term k - Lambda h^2 at v=0.
    w = t(c) - L * g(c)
    a0 = -(bd - L) / (8 * T0 * w)
    b0 = -(t(c) - bd * g(c)) / (8 * (A(d) - A(c)) * w)
    assert not sp.cancel(sp.S(1) / 8 + T0 * g(c) * a0 + (A(d) - A(c)) * b0)
    assert not sp.cancel(bd / 8 + T0 * t(c) * a0 + L * (A(d) - A(c)) * b0)
    G0, J0 = sp.symbols("G0 J0")
    da = -(J0 - L * G0) / (T0 * w)
    db = -(G0 + T0 * g(c) * da) / (A(d) - A(c))
    r = sp.cancel(db - 2 * b0 * da / a0)
    ratio = (t(c) * (bd + L) - 2 * L * g(c) * bd) / (2 * t(c) - (bd + L) * g(c))
    assert not sp.cancel(r.subs(J0, ratio * G0))
    assert sp.cancel(r.diff(J0))
    fixed = {y: 1, c: sp.Rational(2, 3), d: sp.Rational(4, 5)}
    assert not sp.cancel(
        ratio.subs(fixed)
        - (34 * s**2 + 145 * s + 144) / (10 * (6 * s**2 + 38 * s + 45))
    )
    for val in (
        r.diff(J0),
        w,
        bd - L,
        t(d) - L * g(d),
        t(c) - bd * g(c),
        (d - bd) / 2 - L,
        g(d) * t(c) - g(c) * t(d),
    ):
        assert sp.cancel(val.subs(fixed))
    print("Conormal, control-line and pole identities checked.")


if __name__ == "__main__":
    labels()
    finite_and_infinite()
    large_v()
    controls()
