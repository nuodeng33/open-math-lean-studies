"""Independent single-mark check by exact finite differences and Sturm queries.

This adapts position_counts_check.py, using raw coefficient projection in
place of the square formula and Sylvester resultant tests for nonvanishing.
"""

import json
from itertools import pairwise, product
from math import comb
from pathlib import Path

from flint import arb, ctx
from flint import arb_mat as Mat
from flint import arb_poly as Poly

X = Poly([0, 1])
S = X * X
E = [S * S, S, X, Poly([1])]


def raw(z, parts=False):
    H = X**8 + sum(z[i + 1] * X**k for i, k in enumerate([6, 5, 4, 3, 2, 1]))
    L = X**4 + z[43] * S + z[0] * X
    T = H * L
    V = [T, H, *E]

    def form(s, B):
        return sum((z[j + s] * v for j, v in enumerate(B)), Poly([]))

    C = Poly(z[16:23][::-1])
    D = Poly(z[23:30][::-1])
    G = H * (T + z[15] * H + C) + D
    A = (T + form(7, V[1:5])) * (T + form(11, V[1:5]))
    if parts:
        return H, L, T, V, A, G
    y = (A + form(31, V)) * G + z[30] * G**2 + form(37, V)
    assert 1 in y[44] and 0 in y[43]
    return y


def value(z):
    y = raw(z)
    return Mat(43, 1, [y[i] for i in range(43)])


def jac(z):
    # The output has degree at most four in each coordinate separately.
    n = 4
    co = [arb((-1) ** (i + 1) * comb(n, i)) / i for i in range(1, n + 1)]
    v = raw(z)
    cols = []
    for i in range(43):
        f = sum(
            (raw(z[:i] + [z[i] + j] + z[i + 1 :]) - v) * w for j, w in enumerate(co, 1)
        )
        cols.append([f[q] for q in range(43)])
    return Mat(cols).transpose()


def norm(A):
    return max(sum(abs(x) for x in row).upper() for row in A.tolist())


def candidate(nums, log_radius=180, log_bound=24, log_target=206):
    assert len(nums) == 44
    ctx.prec = 650
    z = [(arb(i) / 10**15).mid() for i in nums]
    ctx.prec = 940
    for _ in range(6):
        dy = jac(z).solve(value(z)).entries()
        dy.append(arb(0))
        z = [(v - u).mid() for v, u in zip(z, dy, strict=True)]
    B = jac(z).inv().mid()
    x = [v + arb(0, arb(2) ** (-log_radius)) if i != 43 else v for i, v in enumerate(z)]
    J = jac(x)
    I = Mat([[int(i == j) for i in range(43)] for j in range(43)])
    assert (
        norm(B) < 2**log_bound
        and norm(B * value(z)) < arb(2) ** -380
        and norm(I - B * J) < arb(1) / 4
    )
    assert arb(2) ** -380 + arb(2) ** (log_bound - log_target) < 3 * arb(2) ** (
        -log_radius - 2
    )
    return x


def rows(z):
    return project(*raw(z, True))


def project(H, L, T, V, F, G):
    basis = [
        *V,
        T * T,
        *[T * P for P in (H, L, S, X)],
        H * H,
        H * S,
        H * X,
        L * S,
        L * X,
        S * X,
    ]
    pivots = [*range(7), *range(8, 15), 16, 20, 24]
    proj = Mat([[B[i] for B in basis] for i in pivots]).inv()

    def convert(Z):
        return (proj * Mat(17, 1, [Z[k] for k in pivots])).entries()

    # Test the position at infinity without a coordinate square formula.
    g = convert(G)
    R = sum(a * b for a, b in zip(g[7:11], [H, L, S, X], strict=True))
    cols = [convert(R * v) for v in [H, L, S, X]] + [g]
    assert 0 not in Mat([[r[j] for j in (11, 12, 14, 15, 16)] for r in cols]).det()

    def q(k):
        d = convert(F + k * G)
        m = sum(a * b for a, b in zip(d[7:11], [H, L, S, X], strict=True))
        return [r - 4 * v for r, v in zip(convert(m * m)[11:], d[11:], strict=True)]

    return [
        Poly([b, (c - a) / 2, (a + c - 2 * b) / 2])
        for a, b, c in zip(q(-1), q(0), q(1), strict=True)
    ]


def tarski(D, G):
    def rem(A, B):
        assert 0 not in B[B.degree()]
        return divmod(A, B)[1].truncate(B.degree())

    p = [D, rem(G * D.derivative(), D)]
    while p[-1].degree() > 0:
        p.append(-rem(*p[-2:]))
    assert [v.degree() for v in p] == list(range(D.degree(), -1, -1))
    assert all(0 not in v[v.degree()] for v in p)

    def variation(s):
        signs = [(1 if v[v.degree()] > 0 else -1) * s ** v.degree() for v in p]
        return sum(r * q < 0 for r, q in pairwise(signs))

    return variation(-1) - variation(1)


def independent(z):
    p, a, b, c, d, e = rows(z)
    u = z[1] - 2 * z[43]
    v = z[2] - 2 * z[0]
    h = z[4] - z[1] * z[0] - z[2] * z[43] + 2 * z[43] * z[0]
    assert all(0 not in x for x in (u, v, h, u * v - 2 * h))
    j = u * v - 2 * h
    A = a * a * j + 2 * p * u * (c * h - e * u)
    B = a * (d * u * u - c * j)
    # c*A^2 + a*A*B + up*B^2 is u^2 times the resultant polynomial.
    D0 = c * A * A + a * A * B + u * p * B * B
    assert 0 in D0[10] and 0 not in D0[9]
    D = D0.truncate(10) * (1 / u**2)
    # Remove the built-in exact position before testing the resultant.
    W = (a * b - 2 * p * e) * A * A - 2 * h * p * p * B * B
    W, r = divmod(W, X)
    assert all(0 in w for w in r.coeffs())
    for G in [p, a, A, W]:
        assert (
            not Mat(
                [
                    [D[i - j] if i >= j else arb(0) for j in range(G.degree())]
                    + [G[i - j] if i >= j else arb(0) for j in range(9)]
                    for i in range(G.degree() + 9)
                ]
            )
            .det()
            .contains(0)
        )
    real = tarski(D, Poly([1]))
    positive_twice = real + tarski(D, p)
    assert positive_twice % 2 == 0
    return positive_twice // 2, real


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    data = json.loads(Path(__file__).with_name("one-spectrum-seeds.json").read_text())
    assert [(k, s) for k, s, _, _ in data] == list(product(range(1, 10), (-1, 1)))
    for k, sign, r, nums in data:
        x = candidate(nums)
        assert sign * x[43] > 0 and abs(x[43]) < 2
        assert independent(x) == (k, r)
        print(
            k, sign, r, "contraction, infinity, resultants and real Sturm tests passed"
        )
    print("PASS")
