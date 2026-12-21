"""Exact identities for DESCENT-44-B. Run python -B descent_44_b.py [path to J15]."""

from pathlib import Path
from sys import argv

import sympy as sp

if not __debug__:
    raise RuntimeError("enable assertions")


def regular_octic(path):
    from dyadic_chart import UNIT, Poly, linear, refine, verify
    from seven_cubic import power

    def chart(p):
        H = power(8) + linear(p[:7], [power(i) for i in (6, 5, 4, 3, 2, 1, 0)])
        a, b, c = p[0], p[1], p[3]
        s, t = p[7:9]
        k = c + a * t + b * s - a * b - a * b
        M = (
            power(12)
            + power(10) * s
            + power(9) * t
            + power(7) * k
            + linear(p[9:17], [power(i) for i in (8, 6, 5, 4, 3, 2, 1, 0)])
        )
        E = [power(i) for i in (4, 2, 1, 0)]
        N = H * p[17] + linear(p[18:22], E)
        R = linear(p[22:26], E)
        Y = H * (M * M - N * N) + R * (M + N) + H * p[26] - power(3)
        assert len(Y.c) == 33 and not Y[31].d and not Y[31].v.bound()
        return Poly([Y[i] for i in range(31) if i not in {0, 1, 2, 4}] + [Y[32]])

    row = next(
        v
        for v in (path / "axis-seeds.txt").read_text(encoding="ascii").splitlines()
        if v.startswith("B 3 ")
    )
    p = refine(chart, [int(x) * UNIT // 10**11 for x in row.split()[2:]], 4)
    verify(chart, p, 44, 24, 170, 2)
    assert min(p[:2]) > UNIT // 4 + (UNIT >> 44)
    a, b, c, s, t = p[0], p[1], p[3], p[7], p[8]
    d, e = s - a, t - b
    assert max(map(abs, [a, b, c, d, e])) < 10 * UNIT
    # h=c-ae-bd+2de changes by less than 2^-35 on this box.
    assert abs(c * UNIT - a * e - b * d + 2 * d * e) > UNIT**2 >> 34
    print("B at cubic: both octic heads > 1/4 and residue nonzero")


def verify_bounded_formula():
    a, b, c, d, e, r0, r1, r2, x = sp.symbols("a b c d e D1 D2 D3 x")
    s, t = (1 - 4 * x) / 3, (1 + 2 * x) / 3
    D, U = r0 * r1, (a - 2 * d) * r1 + (b - 2 * e) * r0
    N = x * x + (x - t) ** 2 + s * s
    u, v, w = a + x * r0, b + x * r1, c + x * r2
    l, j = d + s * r0, e + s * r1
    H = 4 * (w - u * v) - 3 * l * j
    V = H - 4 * (c - a * b) + 3 * d * e + d * r1 + e * r0
    z = r2 - l * r1 - j * r0
    # Drop five of the two effective heads after the common projection.
    diff = (
        (w - u * v)
        - l * j
        + (w - t * r2 - (u - t * r0) * (v - t * r1))
        - (2 * (c - a * b) - d * e)
    )
    g = s * (r2 - (a - d) * r1 - (b - e) * r0) + N * D
    assert sp.expand(diff + g) == 0
    assert (
        sp.expand(s * V + (4 * x * N + 4 * x * x * s + 3 * s**3) * D - 4 * x * g) == 0
    )
    h = w - u * j - v * l + 2 * l * j
    assert (
        sp.expand(h - (c - a * e - b * d + 2 * d * e) - x * z + s * U - 2 * s * s * D)
        == 0
    )
    print("B limiting head and residue substitutions. PASS")


def bounded():
    x, D, U, V, h = sp.symbols("x D U V h")
    r, t = (1 - 4 * x) / 3, (1 + 2 * x) / 3
    N = x**2 + (x - t) ** 2 + r**2
    z = U - (N / r + 2 * r) * D
    A = sp.cancel(r * V + (4 * x * N + 4 * x**2 * r + 3 * r**3) * D)
    B = sp.cancel(r**2 * (z * (z - t * D) - 2 * (h + x * z - r * U + 2 * r**2 * D) * D))
    assert A.as_poly(x).degree() == 3 and B.as_poly(x).degree() == 4
    F = sp.cancel(-531441 * sp.resultant(A, B, x) / (64 * D**4))
    assert F.as_poly(D, U, V, h).is_homogeneous
    assert F.as_poly(D, U, V, h).total_degree() == 6
    assert F.as_poly(V).degree() == 4 and F.coeff(V, 4) == -14641 * D**2
    a, b = (F.subs({D: 1, U: u, V: -3, h: g}) for u, g in [(16, 40), (8, 0)])
    p = F.subs({D: 1, U: 0, h: 0})
    q = F.diff(U).subs({D: 1, U: 0, h: 0})
    assert (
        a and b and sp.gcd(p, p.diff(V)) == sp.gcd(p, (V + 3) * p.diff(V) - 8 * q) == 1
    )
    print("F(1,16,-3,40), F(1,8,-3,0):", a, b)
    print("two univariate gcds: both one")


def escaping():
    a, b, c, s, t, k, h, A, B, C, a0, b0, c0, r, z, m, y, p = sp.symbols(
        "a b c s t k h A B C a0 b0 c0 r z m y p"
    )
    T = {12: 1, 10: s, 9: t, 7: k, 6: r * (a - a0), 5: r * (b - b0), 3: r * (c - c0)}
    R = {8: 1, 6: a, 5: b, 3: c}

    def mul(P, Q, j):
        return sum(P[i] * Q[j - i] for i in P if j - i in Q)

    def lam(P):
        return (
            P.get(7, 0)
            - b * P.get(10, 0)
            - a * P.get(9, 0)
            + (2 * a * b - c) * P.get(12, 0)
        )

    def sh(i):
        return lam({j + i: v for j, v in T.items()})

    Q = {i: -z / (2 * r) * mul(T, T, i) - m * mul(T, R, i) for i in range(7, 17)}
    e0 = (
        lam(Q)
        - Q[16] * sh(4)
        - (Q[14] - s * Q[16]) * sh(2)
        - (Q[13] - t * Q[16]) * sh(1)
    )
    e1 = (
        lam({i: mul(R, R, i) for i in range(7, 17)})
        - sh(4)
        - (2 * a - s) * sh(2)
        - (2 * b - t) * sh(1)
    )
    chi = Q[11] - (k - 2 * s * t) * Q[16] - t * Q[14] - s * Q[13]
    P = sp.expand(r * (h * e0 - chi * e1))
    S, J = (A - a) / 3, (B - b) / 3
    d, e = S - a, J - b
    octic = a * b + (C + 3 * d * e) / 4
    P = sp.expand(
        P.subs(
            {
                s: S,
                t: J,
                c: octic,
                h: octic - a * e - b * d + 2 * d * e,
                k: octic + a * e + b * d,
            }
        )
    )
    for q in (a, b):
        W = sp.Poly(P, r, q)
        assert max(2 * i + j for (i, j) in W.monoms()) == 8
        form = sum(v * y ** (i - 1) for (i, j), v in W.terms() if 2 * i + j == 8)
        v = sp.factor(form.subs({z: -2 * m / 3, a0: a, b0: b}))
        if q == a:
            assert (
                sp.expand(
                    v / m
                    - (
                        (88 * B**2 - 866 * B * b + 2137 * b**2) / 2187
                        + (-2 * B + 11 * b) * (-B + 5 * b) * y / 9
                        - (-2 * B + 11 * b) ** 2 * y**2 / 9
                    )
                )
                == 0
            )
            C1 = v.subs(y, -m / (27 * (1 - m))).subs(
                m, 3 * (p - 3 * b) / (2 * (B - 4 * b))
            )
            n = sp.cancel(
                C1 * 1458 * (-B + 4 * b) * (-2 * B - b + 3 * p) ** 2 / (3 * b - p)
            )
            assert sp.Poly(n, b).degree() == 4 and n.coeff(b, 4) == 3325
        else:
            v = sp.expand(v.subs(m, 1))
            assert (
                sp.expand(
                    v
                    - (
                        sp.Rational(16, 243)
                        + (-2 * A + 11 * a) * y / 9
                        - (-2 * A + 11 * a) ** 2 * y**2 / 9
                    )
                )
                == 0
            )
            C1 = v.subs(y, -1 / (9 * ((3 * p - a) / 2 - A)))
            n = sp.cancel(C1 * 729 * (-2 * A - a + 3 * p) ** 2 / 2)
            assert sp.Poly(n, a).degree() == 2 and n.coeff(a, 2) == -119
    print("escape residues: weights 8,8 and nonzero leading coefficients 3325,-119")


if __name__ == "__main__":
    verify_bounded_formula()
    bounded()
    escaping()
    path = (
        Path(argv[1])
        if len(argv) > 1
        else Path(__file__).resolve().parent.parent / "degree32/function-field-abc/J15"
    )
    regular_octic(path)
    print("PASS")
