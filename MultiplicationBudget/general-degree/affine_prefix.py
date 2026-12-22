"""Symbolic identities used in AFFINE-PREFIX.md."""

import sympy as sp


def zero(*exprs):
    for e in exprs:
        assert sp.expand(e) == 0, e


X, x, q, u, v, w, a, t = sp.symbols("X x q u v w a t")
y, z, lo, c, d, b = sp.symbols("y z lo c d b")
A = v + 5 * u**2 / 8
B = w + 3 * u * v / 2 + 5 * u**3 / 8


def row(P, i):
    return sp.expand(P).coeff(X, i)


def ell(P):
    return row(P, 3) - u * row(P, 4) - v * row(P, 5) - w * row(P, 6)


def L(P, U, V):
    return (
        row(P, 3)
        + 4 * q * row(P, 4)
        + (10 * q**2 - U) * row(P, 5)
        + (20 * q**3 - 6 * U * q - V) * row(P, 6)
    )


def coordinates():
    for i in range(7):
        zero(ell((a * X + q + a * u / 4) ** i) - a**3 * L(X**i, A * a**2, B * a**3))
    p = ell((X + x) ** 6)
    zero(
        p.subs(x, x + u / 4) - 20 * x**3 + 6 * A * x + B,
        sp.discriminant(p, x) - 2160 * (8 * A**3 - 5 * B**2),
    )
    for s in (11, 12):
        W = X**s + sum(c * X**i for i, c in enumerate(sp.symbols(f"w:{s}")))
        R = sum(c * X**i for i, c in enumerate(sp.symbols(f"r:{s}")))
        if s == 11:
            H = t * R + 2 * W * (X / 2 + z - row(W, 10) / 2)
            zero(row(H, 11) - 2 * z)
            assert all(sp.degree(row(H, i), z) <= 1 for i in range(11))
        else:
            H = t * R + W
            zero(row(H, 11) - t * row(R, 11) - row(W, 11))
            assert all(sp.degree(row(H, i), t) <= 1 for i in range(12))
        zero(row(H, 12) - 1)
    print("Affine functional, discriminant and leading rows at 22 and 24 verified.")


def open_point():
    n = X**6 + y * X**4 + B * X**3
    W = n**2 - X**3
    H = W + t * X**3
    J = sp.expand(H - n**2)
    F, G = L(n, A, B), L(J, A, B)
    F0, G0 = [f.subs({q: 0, t: 1}) for f in (F, G)]
    det = sp.Matrix([F, G]).jacobian([q, t]).det()
    zero(F0, G0, G - (t - 1), det.subs({q: 0, t: 1}) - 4 * y + 6 * A)
    print("Open point at degree 24: determinant 4*y-6*A.")


def roots():
    H = X**12 + 2 * z * X**11
    n = X**6
    for i in range(5, 0, -1):
        n += row(H - n**2, 6 + i) * X**i / 2
    J = sp.expand(H - n**2)
    E = J - row(J, 6) * n
    zero(
        n
        - X**6
        - z * X**5
        + z**2 * X**4 / 2
        - z**3 * X**3 / 2
        + 5 * z**4 * X**2 / 8
        - 7 * z**5 * X / 8
    )
    zero(
        row(E, 5) - 33 * z**7 / 8,
        row(E, 4) + 165 * z**8 / 64,
        row(E, 3) - 77 * z**9 / 32,
    )
    g = sp.cancel(L(E, 0, 0) / row(E, 5))
    N = sp.expand(L(n, g, 0))
    zero(L(n, g, N), L(E, g, N))
    g0 = sp.cancel(g.subs(q, x * z) / z**2)
    N0 = sp.cancel(N.subs(q, x * z) / z**3)
    zero(
        g0 - 10 * (x - sp.Rational(1, 8)) ** 2 - sp.Rational(41, 96),
        N0 + 40 * x**3 - 15 * x**2 + 3 * x + sp.Rational(1, 12),
    )
    first = 9 - 80 * b + 260 * b**2
    second = 2800 - 2700 * b + 62100 * b**2
    zero(
        108 * (8 * g0**3 - 5 * N0**2).subs(x, b + sp.Rational(1, 6))
        - first
        - b**2 * second
    )
    for Q in (first, second):
        assert sp.discriminant(Q, b) < 0 and Q.coeff(b, 2) > 0
    G = 10 * q**2 + c * q + d
    NN = 20 * q**3 + 10 * z * q**2 + 4 * y * q + lo - (z + 6 * q) * G
    assert sp.degree(8 * G**3 - 5 * NN**2, q) == 4
    print(
        "E rows and two positive quadratics verified. Discriminant degree at most four for arbitrary data."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    coordinates()
    open_point()
    roots()
    print("PASS")
