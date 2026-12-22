"""Independent check with the two real products and real Sturm counts.

The proposals, stored as integers, are shared. All residuals are formed
directly with signed spacings. No import from the polar derivative or
complex disk calculation.
"""

import json
from itertools import pairwise
from math import comb
from pathlib import Path

from flint import arb, ctx
from flint import arb_mat as Mat
from flint import arb_poly as Poly

X = Poly([0, 1])
S = X * X
E = [S * S, S, X, Poly([1])]


def raw(z, parts=False):
    H = X**8 + sum(z[i] * X**k for i, k in enumerate([6, 5, 3, 4, 2, 1]))
    L = X**4 + z[6] * S + z[7] * X
    T = H * L
    V = [T, H, *E]

    def form(s, B):
        return sum((z[j + s] * v for j, v in enumerate(B)), Poly([]))

    M = T + form(15, V[1:5])
    R = H + form(19, E[:3])
    N = form(22, V[1:5])
    K = form(26, V[1:5])
    t = z[30].sqrt()

    def operand(pair, sign):
        return M + pair * N + sign * t * (R + pair * K)

    def product(s):
        return operand(1, s) * operand(-1, s)

    p = product(1)
    q = product(-1)
    G = (p - q) * (arb(1) / (4 * t)) + form(38, V)
    F = (p + q) * arb("0.5") + form(32, V)
    if parts:
        return H, L, T, V, F, G
    y = (F + z[31] * G) * G + form(8, V)
    assert 1 in y[44] and 0 in y[43] and all(0 in y[i] for i in range(45, 49))
    return y


def value(z, w):
    return Mat(43, 1, [f - int(i == w) for i, f in enumerate(raw(z).coeffs()[:43])])


def jac(z):
    n = 5
    co = [arb((-1) ** (i + 1) * comb(n, i)) / i for i in range(1, n + 1)]
    v = raw(z)
    cols = []
    for i in range(44):
        if i == 14:
            continue
        f = sum(
            (raw(z[:i] + [z[i] + j] + z[i + 1 :]) - v) * w for j, w in enumerate(co, 1)
        )
        cols.append([f[q] for q in range(43)])
    return Mat(cols).transpose()


def norm(A):
    return max(sum(abs(x) for x in row).upper() for row in A.tolist())


def candidate(w, nums):
    assert nums[14] == 0
    z = [(arb(i) / 10**15).mid() for i in nums]
    for _ in range(6):
        dy = jac(z).solve(value(z, w)).entries()
        dy.insert(14, arb(0))
        z = [(v - u).mid() for v, u in zip(z, dy, strict=True)]
    B = jac(z).inv().mid()
    x = [v + arb(0, arb(2) ** -280) if i != 14 else v for i, v in enumerate(z)]
    J = jac(x)
    I = Mat([[int(i == j) for i in range(43)] for j in range(43)])
    assert (
        norm(B) < 2**18
        and norm(B * value(z, w)) < arb(2) ** -350
        and norm(I - B * J) < arb(1) / 4
    )
    return x


def rows(z):
    H, L, T, V, F, G = raw(z, True)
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
    assert [v.degree() for v in p] == list(range(9, -1, -1))
    assert all(0 not in v[v.degree()] for v in p)

    def variation(s):
        signs = [(1 if v[v.degree()] > 0 else -1) * s ** v.degree() for v in p]
        return sum(r * q < 0 for r, q in pairwise(signs))

    return variation(-1) - variation(1)


def independent(z):
    p, a, b, c, d, e = rows(z)
    u = z[0] - 2 * z[6]
    v = z[1] - 2 * z[7]
    h = z[2] - z[0] * z[7] - z[1] * z[6] + 2 * z[6] * z[7]
    j = u * v - 2 * h
    A = a * a * j + 2 * p * u * (c * h - e * u)
    B = a * (d * u * u - c * j)
    # c*A^2 + a*A*B + up*B^2 is u^2 times the resultant polynomial.
    D0 = c * A * A + a * A * B + u * p * B * B
    assert 0 in D0[10] and 0 not in D0[9]
    D = D0.truncate(10) * (1 / u**2)
    # The only simultaneous values of the no-correction condition are the two marks.
    W = (a * b - 2 * p * e) * A * A - 2 * h * p * p * B * B
    W, r = divmod(W, Poly([-4 * z[30], 0, 1]))
    assert all(0 in w for w in r.coeffs())
    for G in [a, A, W]:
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
    return (real + tarski(D, p)) // 2, real


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    ctx.prec = 830
    for w in (3, 21):
        data = json.loads(Path(__file__).with_name(f"positions-{w}.json").read_text())
        assert len(data) == 16
        us = []
        for k, sign, r, nums in data:
            x = candidate(w, nums)
            h = x[2] - x[0] * x[7] - x[1] * x[6] + 2 * x[6] * x[7]
            assert sign * h > 0 and x[30] > 0
            assert independent(x) == (k, r)
            assert all(abs(x[0] - v) > arb(2) ** -20 for v in us)
            us.append(x[0])
        print(w, "16 direct product contractions and real Sturm tests passed")
    print("PASS")
