"""Signed real intersection at loss seven in the six-product vertical family."""

import sympy as sp

from vertical_lines32 import a, c, chart, l

m, n, r, d, t, s, z = sp.symbols("m n r d t s z")
h = c[9]


def head(p, j):
    """Largest power of L after l=L^2, a=z L^j, and its coefficient."""
    terms = sp.Poly(p, a, l).terms()
    top = max(j * i + 2 * k for (i, k), v in terms)
    return top, sp.factor(sum(z**i * v for (i, k), v in terms if j * i + 2 * k == top))


def setup():
    F, G, J = chart()
    line = {
        c[i]: c[i] + s * w
        for i, w in [(7, 1), (8, t), (10, m), (11, n), (12, r), (13, d)]
    }
    p, q, u = [f.xreplace(line).expand() for f in (F, G, J)]
    A, B, C = [f.coeff(s) for f in (p, q, u)]
    assert all(
        f == 0
        for f in (
            sp.expand(p - F - s * A),
            sp.expand(q - G - s * B),
            sp.expand(u - J - s * C),
        )
    )
    assert sp.expand(A - 4 * a * (t - l) + 2 * m) == 0
    assert sp.expand(B - 12 * a * ((t - 2 * l) * a + (t - l) * l**2) + 2 * r) == 0
    C0 = (
        28 * a**3
        + 2 * c[2] * a**2
        + (80 * l * l - 72 * t * l) * a**2
        + 4 * a * l * (c[2] - 4 * l * l) * (l - t)
        + n * (8 * l * l - 6 * a - c[2])
        - 2 * d
    )
    assert sp.expand(C - C0) == 0
    P = (A * G - B * F).expand()
    T = (A * J - C * F).expand()
    assert sp.degree(P, a) == 7 and sp.expand(P.coeff(a, 7) - 224 * (l + 2 * t)) == 0
    assert sp.degree(T, a) == 8 and T.coeff(a, 8) == -1568
    assert (
        sp.expand(
            (t - l) ** 2 * B.subs(a, m / (2 * (t - l)))
            - (3 * m * m * (t - 2 * l) + (6 * m * l * l - 2 * r) * (t - l) ** 2)
        ).cancel()
        == 0
    )
    return F, G, J, A, B, C, P, T


def outer(P, T):
    p = 2 * z**4 - 24 * z**3 - 90 * z * z - 40 * z - 3
    q = 14 * z**5 - 308 * z**3 - 252 * z * z - 47 * z - 2
    deg, f = head(P, 4)
    assert deg == 30 and sp.expand(f - 112 * z**3 * p) == 0
    deg, g = head(T, 4)
    assert deg == 32 and sp.expand(g + 112 * z**3 * q) == 0
    assert sp.gcd(p, p.diff(z)) == 1 and sp.gcd(p, q) == 1
    print("four distinct leading branches and nonzero third row")


def at(p, j, power, value):
    n, q = head(p, j)
    assert n == power and sp.expand(q - value) == 0, (n, q)


def branches(F, G, J, A, B, C, P, T):
    outer(P, T)
    at(P, 1, 21, -24 * z * (14 * z * z + m))
    at(T, 1, 23, 32 * z * (7 * z * z - m))
    at(P, -14, 6, 4 * h * m - 24 * m * z)
    at(T, -14, 8, 12 * h * m - 32 * m * z)
    assert 8 + 4 * 16 + 23 + 4 == 99
    sep = sp.resultant(F, A, a)
    assert sp.degree(sep, l) == 12 and sp.expand(sep.coeff(l, 12) + 2048 * m) == 0
    print("m nonzero: lengths 99 and 12, excess 87")
    F, G, J, A, B, C, P, T = [p.subs({m: 0, n: 0}) for p in (F, G, J, A, B, C, P, T)]
    at(P, -1, 15, 8 * z * (r - 42 * z * z))
    at(T, -1, 17, 224 * z**3)
    at(P, -14, 2, 4 * r * (2 * z - h))
    at(F, -14, 2, 4 * z - 2 * h)
    at(G, -14, 6, 12 * z - 2 * h)
    at(J, -14, 8, 16 * z - 6 * h)
    at(A, -14, -12, -4 * z)
    at(B, -14, 0, -2 * r)
    at(C, -14, 0, -2 * d)
    assert 8 + 4 * 16 + 17 - 2 == 87
    sep = sp.resultant(F, A, a).expand()
    assert sp.degree(sep, l) == 6 and sp.expand(sep.coeff(l, 6) + 2048 * h) == 0
    print("m=n=0 and r nonzero: lengths 87 and 6, excess 81")


def signed_test(F, G, J, A, B, C, P, T):
    F, G, J, A, B, C, P, T = [p.subs(m, 0) for p in (F, G, J, A, B, C, P, T)]
    # n*r nonzero. Positive and negative ends of l.
    for sign in [1, -1]:
        p, q, aa, bb, cc = [u.subs(l, sign * l) for u in (P, T, A, B, C)]
        at(p, -1, 15, 8 * z * (r - 42 * sign * z * z))
        at(q, -1, 19, -32 * n * z)
        at(aa, -1, 1, -4 * sign * z)
        at(p, -14, 2, 8 * r * z - 4 * sign * h * r)
        at(G.subs(l, sign * l), -14, 6, 12 * z - 2 * sign * h)
        at(bb, -14, 0, -2 * r)
        at(cc, -14, 4, 8 * n)
    jac = A.diff(a) * B.diff(l) - B.diff(a) * A.diff(l)
    assert sp.expand(jac.subs(l, t) + 96 * t * a * a) == 0
    assert sp.expand(B.subs(l, t) + 12 * t * a * a + 2 * r) == 0
    # For t=0 the reciprocal polynomial has leading form 224*l + 112*r*v^2.
    v = sp.Symbol("v")
    D = sp.cancel(v**7 * P.subs({t: 0, a: 1 / v, l: z * v * v})).expand()
    assert sp.degree(D, v) >= 2
    assert D.coeff(v, 0) == D.coeff(v, 1) == 0
    assert sp.expand(D.coeff(v, 2) - 224 * z - 112 * r) == 0
    print(
        "signed degree: both inner scales, finite crossing and reciprocal crossing passed"
    )


def examples(F, G, J, A, B, C, P, T):
    # Direct Sylvester resultants at fixed rational data.
    for k, params in [
        (87, (1, 0, 2, -2, 3)),
        (87, (-1, 1, 0, 3, 0)),
        (81, (0, 0, 0, 2, 1)),
    ]:
        data = {b: i % 5 - 2 for i, b in enumerate(c)}
        data.update(zip((m, n, t, r, d), params, strict=True))
        assert data[h] != 0
        a0, b0, c0, p0, q0, f0 = [p.xreplace(data).expand() for p in (A, B, C, P, T, F)]
        R = sp.Poly(sp.resultant(p0, q0, a), l)
        Q = sp.Poly(sp.resultant(f0, a0, a), l)
        K = R.exquo(Q)
        real_count = sum(mult for interval, mult in K.intervals())
        assert K.degree() == k and real_count > 0 and real_count % 2 == 1
        assert sp.groebner([a0, b0, c0], a, l).contains(sp.S.One)
        print(
            params,
            "full and excluded resultant degrees",
            R.degree(),
            Q.degree(),
            "real roots",
            real_count,
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    polys = setup()
    branches(*polys)
    signed_test(*polys)
    examples(*polys)
