"""Independent direct-products and Sturm check of the degree-44 zero-mark counts.

Here coefficient differences give the exact polynomial derivative.
The projected square and Sturm routine are shared with the independent
one-mark check. This file does not import the primary interval solvers.
"""

import json
from math import comb
from pathlib import Path

from flint import arb, ctx
from flint import arb_mat as Mat
from flint import arb_poly as Poly

from onespectrum_check import candidate, independent, norm, project, tarski

X = Poly([0, 1])
S = X * X
E = [S * S, S, X, Poly([1])]


def raw(z, parts=False):
    H = X**8 + sum(z[i] * X**k for i, k in enumerate((6, 5, 3, 4, 2, 1)))
    L = X**4 + z[6] * S + z[7] * X
    T = H * L
    V = [T, H, *E]
    U = [H, L, S, X]
    low = [H**2, H * S, H * X, L * S, L * X, S * X]

    def term(n, base):
        return sum((z[n + j] * v for j, v in enumerate(base)), Poly([]))

    P = term(14, U)
    R = H + term(18, U[1:])
    F = T**2 + T * P + term(21, low) + term(33, V)
    G = T * R + term(27, low) + term(39, V)
    if parts:
        return H, L, T, V, F, G
    Y = F * G + term(8, V)
    assert Y[44] == 1 and Y[43] == 0
    output = [Y[i] for i in range(43)]
    if len(z) == 46:
        ell = z[45]
        a = P + ell * R
        # (L X) coefficient of the square modulo V, by degrees 8 and 5.
        s = z[15] + ell * z[18]
        hcoef = z[14] + ell
        low_square = (a - hcoef * H) ** 2 - s**2 * H
        output.extend(
            [
                hcoef**2 - 4 * (z[21] + ell * z[27]),
                low_square[5] - 4 * (z[25] + ell * z[31]),
            ]
        )
    return Mat(len(output), 1, output)


def derivative(z):
    n = 4
    f = raw(z)
    co = [arb((-1) ** (j + 1) * comb(n, j)) / j for j in range(1, n + 1)]
    cols = []
    for i in range(1 if len(z) == 46 else 2, len(z)):
        v = Mat(f.nrows(), 1)
        for j, a in enumerate(co, 1):
            v += a * (raw(z[:i] + [z[i] + j] + z[i + 1 :]) - f)
        cols.append(v.entries())
    return Mat(cols).transpose()


def solve(raw_seed, rad, bound, target, head=None):
    z = [arb(k) / 10**15 for k in raw_seed]
    n = 45 if len(z) == 46 else 43
    h = z[:-n] if head is None else head
    z = [a.mid() for a in h] + z[-n:]
    for _ in range(6):
        step = derivative(z).solve(raw(z)).entries()
        z = z[:-n] + [(a - v).mid() for a, v in zip(z[-n:], step, strict=True)]
    C = derivative(z).inv().mid()
    r = arb(2) ** (-rad)
    box = h + [v + arb(0, r) for v in z[-n:]]
    J = derivative(box)
    I = Mat([[int(i == j) for j in range(n)] for i in range(n)])
    assert norm(C * raw(h + z[-n:])) < r / 16 and norm(C) < arb(2) ** bound
    assert norm(I - C * J) < arb(1) / 4
    assert r / 16 + arb(2) ** (bound - target) + r / 4 < r
    return box, J


def coprime(D, G):
    n, m = D.degree(), G.degree()
    assert (
        0
        not in Mat(
            [
                [D[i - j] if i >= j else arb(0) for j in range(m)]
                + [G[i - j] if i >= j else arb(0) for j in range(n)]
                for i in range(m + n)
            ]
        ).det()
    )


def check(z, J):
    p, a, b, c, d, e = project(*raw(z, True))
    u, v = z[0] - 2 * z[6], z[1] - 2 * z[7]
    h = z[2] - z[0] * z[7] - z[1] * z[6] + 2 * z[6] * z[7]
    j = u * v - 2 * h
    assert all(0 not in y for y in [u, v, h, j, p[1] ** 2 - 4 * p[0] * p[2]])
    assert h * z[0] > 0
    A = a * a * j + 2 * p * u * (c * h - e * u)
    B = a * (d * u * u - c * j)
    D = (c * A * A + a * A * B + u * p * B * B) * (1 / u**2)
    assert 0 in D[10] and 0 not in D[9]
    D = D.truncate(10)
    H = (a * b - 2 * p * e) * A * A - 2 * h * p * p * B * B
    for pol in [a, A, H]:
        coprime(D, pol)
    tot = tarski(D, Poly([1]))
    if len(z) == 46:
        x = z[-1]
        assert tot == 9 and 0 in p(x) and 0 in d(x) and 0 not in b(x)
        # Tangent to the fixed-target weak family with dv=1, holding ell fixed.
        rhs = Mat(43, 1, [-J[i, 0] for i in range(43)])
        W = Mat([[J[i, j] for j in range(1, 44)] for i in range(43)])
        tangent = Mat(45, 1, [arb(1), *W.solve(rhs).entries(), arb(0)])
        w = J * tangent
        dp = (
            (a(x) ** 4)
            * j
            * (w[43, 0] * J[44, 44] - w[44, 0] * J[43, 44])
            / D.derivative()(x)
        )
        assert dp > arb("1.59") and dp < arb("1.60")
        print("fixed-target tangent", dp.str(8))
        D, rem = divmod(D, X - x)
        assert all(0 in y for y in rem.coeffs())
    count = tarski(D, Poly([1])) + tarski(D, p)
    assert count % 2 == 0
    return count // 2, tot


def run():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ctx.prec = 940

    def data(name):
        return json.loads(
            Path(__file__).with_name(name + ".json").read_text(encoding="ascii")
        )

    neg = data("weak-wall-seeds")
    x, M = solve(neg[-1], 270, 25, 300)
    assert x[0] == arb(-3) / 4 and check(x, M) == (8, 9)
    hs = [x[3]]
    for k, d in zip([*range(8), 9], neg[:-1], strict=True):
        z, J = solve(d, 180, 25, 300, [x[0], x[1] + arb(0, arb(2) ** -255)])
        assert check(z, J)[0] == k and all(0 not in z[3] - t for t in hs)
        hs.append(z[3])
    print("crossing and nine shared-head counts passed")
    for k, real, d in data("weak-positive-seeds"):
        z, J = solve(d, 220, 30, 300)
        assert z[0] > 0 and z[0] < 2 and check(z, J) == (k, real)
    print("ten positive-head counts passed")
    eleven = data("shared-positions")
    y = candidate(eleven[-1], 280, 25, 310)
    assert y[43] == 1 and independent(y)[0] == 2
    hs = [y[3]]
    for k, d in enumerate(eleven[:-1]):
        z, J = solve(d, 180, 25, 310, y[1:3])
        assert check(z, J)[0] == k and all(0 not in z[3] - t for t in hs)
        hs.append(z[3])
    print("eleven pencils with one shared three-product space passed")
    print("PASS")


if __name__ == "__main__":
    run()
