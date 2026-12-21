"""Ranks for the seven complete continuations at 56.

Use a single general parameter instance, with all seven products and
tests interpreted as identities over the rationals. The calculations
below are reductions of nonzero minors modulo 1009. See FULL-ENDINGS.md
for the necessary rank upper bounds and for the real tests.
"""

from inverse_jet import P as prime
from inverse_jet import (
    X,
    data,
    diff,
    inv,
    ker,
    lin,
    mul,
    newpoint,
    plus,
    rank,
    scale,
    transpose,
    trim,
)

if not __debug__:
    raise RuntimeError("enable assertions")


def projection_rank(columns):
    return rank([row + [0] * (57 - len(row)) for row in columns])


def gain(base, columns):
    return projection_rank(base + columns) - projection_rank(base)


def radical(base, columns):
    mat = transpose([row + [0] * (57 - len(row)) for row in base + columns])
    return [v[-len(columns) :] for v in ker(mat) if any(v[-len(columns) :])]


def times(f, columns):
    return [mul(f, c) for c in columns]


def powers(n):
    return [X(i) for i in range(n + 1)]


def square(rows):
    return [mul(a, b) for i, a in enumerate(rows) for b in rows[: i + 1]]


def reduce(p, rows):
    for q in rows:
        i = len(trim(q)) - 1
        if i < len(p):
            p = diff(p, scale(p[i] * inv(q[i]), q))
    return trim(p)


def quotient(f, g, low):
    # Quotient at infinity indexed by actual exponent down to low.
    a, b = trim(f)[::-1], trim(g)[::-1]
    deg = len(a) - len(b)
    z = []
    for i in range(deg - low + 1):
        v = (a[i] if i < len(a) else 0) - sum(
            c * z[i - j] for j, c in enumerate(b[: i + 1]) if j
        )
        z.append(v * inv(b[0]) % prime)
    return {deg - i: v for i, v in enumerate(z)}


point = newpoint(43)
_, L, H, T, V, P, G, _ = data(point)
G = reduce(G, V)
P = reduce(P, [G, *V])
W = V + [P, G]
U = V[:-1]
h = (H[3] - H[6] * L[1] - H[5] * L[2] + 2 * L[1] * L[2]) % prime
assert h == 367
V2 = powers(6) + times(H, powers(6)) + [mul(H, H), mul(H, T), mul(T, T)]
V3 = powers(26) + [mul(H, H, T), mul(H, T, T), mul(T, T, T)]
V4 = powers(38) + [mul(H, H, T, T), mul(H, T, T, T), mul(T, T, T, T)]
W2 = square(W)
assert (
    projection_rank(V2) == 17
    and projection_rank(V3) == 30
    and projection_rank(V4) == 42
)
assert projection_rank(W2) == 30 and gain(V2, times(P, U) + times(G, U)) == 10


def mixed():
    A = plus(P, scale(3, G))
    B = plus(P, scale(9, G))
    D = plus(H, X(2), X(1), X(4), X(0))
    base = W + times(D, V2)
    assert projection_rank(base) == 24
    assert gain(base, times(mul(D, A), U) + times(mul(D, B), U)) == 10
    print("38 residue space 24, linear gain 10")
    k = 17
    J = powers(22) + [mul(T, T), mul(D, H, T), mul(D, T, T)]
    I = powers(34) + [mul(T, T, T), mul(D, H, T, T), mul(D, T, T, T)]
    assert projection_rank(I) == 38 and gain(I, [mul(B, G)]) == 1
    cols = times(plus(mul(D, A), scale(k, G)), V) + times(mul(D, B), U) + times(B, U)
    assert projection_rank(J) == 26 and gain(J, cols) == 12
    rel = radical(J, cols)
    assert len(rel) == 4

    def decode(v):
        return lin(v[:6], V), plus(mul(D, lin(v[6:11], U)), lin(v[11:16], U))

    v, u = zip(*(decode(w) for w in rel))
    e, f = decode(newpoint(16, seed=6))
    out, inner = plus(B, e), plus(mul(D, A), scale(k, G), f)
    linear = [plus(mul(out, y), mul(inner, x)) for x, y in zip(v, u, strict=True)]
    double = [
        mul(v[i], u[j]) if i == j else plus(mul(v[i], u[j]), mul(v[j], u[i]))
        for i in range(4)
        for j in range(i + 1)
    ]
    small = W + times(D, V)
    assert projection_rank(small) == 13
    assert gain(small, double) == 3 and gain(small + double, linear) == 4
    print("41 projected gains 1, 12, 4 after removing three quadratic directions")
    D = plus(T, H, X(2), X(1), scale(33, L))
    assert gain(V4, [mul(A, G, L)]) == 1
    for case in (39, 40, 42):
        extras = [] if case == 39 else [mul(G, G) if case == 40 else mul(A, A)]
        cols = [mul(A, G)] + extras + times(mul(A, D), U) + times(mul(G, D), U)
        assert gain(V3, cols) == len(cols)
        print(case, "quartic gain 1, remaining linear gain", len(cols))


def squared():
    for case in (43, 44):
        D = plus(H, X(2), X(1), X(4)) if case == 44 else plus(X(4), X(1), X(2))
        A = G if case == 44 else plus(P, scale(3, G))
        if case == 43:
            assert D[2] != L[2]
        else:
            c = quotient(P, G, 0)[0]
            mean = plus(mul(D, G), scale(23, P), scale(11, G))
            rows = []
            for B in (G, diff(mul(G, plus(L, [c])), P)):
                q = quotient(mul(mean, B), mul(P, P), -5)
                rows.append([q.get(j, 0) for j in (-2, -3, -5)])
            assert rank(rows) == 2
            print("44 head matrix", rows)
        S = W + times(D, U)
        assert projection_rank(S) == 13
        M = plus(mul(A, D), lin(newpoint(len(S), 4), S))
        for stage, (dim, kdim, remaining) in enumerate(
            ((13, 38 if case == 43 else 40, 7), (7, 32, 1))
        ):
            assert len(S) == dim
            K = W2 + square(S)
            assert projection_rank(K) == kdim
            if stage == 0:
                assert gain(K, powers(30 if case == 43 else 34)) == 0
            rel = radical(K, times(M, S))
            assert len(rel) == remaining
            S = [lin(v, S) for v in rel]
            print(
                case, "mean dimension", dim, "square span", kdim, "remaining", remaining
            )
        assert len(trim(S[0])) == 1
        N = plus(P, scale(8, G))
        assert gain(V2, [M, *times(N, U)]) == 6


if __name__ == "__main__":
    mixed()
    squared()
    print("PASS")
