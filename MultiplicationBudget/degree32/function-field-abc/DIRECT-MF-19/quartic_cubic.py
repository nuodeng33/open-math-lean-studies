"""The B chart over R[t,eps]/(eps^4); full division and homogeneous reduction."""

import sympy as s

if not __debug__:
    raise RuntimeError("Use exact checks with assertions enabled.")

xx = s.symbols("a b c d e i j k l m n v w g r")
params = s.symbols("pa ma ga qa za")
a, b, c, d, e, i, j, k, l, m, n, v, w, g, r = xx
pa, ma, ga, qa, za = params
q = a + d / 2
P = [[c, b, a, 1], [i, j, -k / 2], [l, m, -n / 2], [r, g - 3 * k * n]]
D = [[e, d, 1], [v, k], [w, n], [g]]
Y = [[0] * 8 + [1], [0], [0] * 4 + [ga, qa, za], [0] * 4 + [ma, pa, 3]]


def coeff(A, i, j):
    if i < 0 or j < 0 or i >= len(A) or j >= len(A[i]):
        return 0
    return A[i][j]


def quotient(Y, D, b):
    Q = [[0] * (b + 1) for _ in range(4)]
    R = [[0] * (len(D[0]) - 1) for _ in range(4)]
    top = len(D[0]) - 1
    for i in range(4):
        for j0 in range(b + top, -1, -1):
            u = coeff(Y, i, j0) - sum(
                aa * coeff(Q, i - z, j0 - j)
                for z in range(i + 1)
                for j, aa in enumerate(D[z])
                if (z, j) != (0, top)
            )
            if j0 >= top:
                Q[i][j0 - top] = u
            else:
                R[i][j0] = u
    return Q, R


Q, R = quotient(Y, P, 5)
W, V = quotient(Q, D, 3)
be = R[0][2]
fs = []
for i0 in [1, 2]:
    fs.extend(
        (
            W[i0][1] - P[i0][1] + 2 * q * D[i0][1],
            V[i0][1],
            R[i0][2],
            R[i0][1] - be * D[i0][1],
        )
    )
fs.extend(
    (
        W[3][1] - P[3][1],
        W[3][0] - P[3][0] + 2 * q * g,
        V[3][1],
        V[3][0],
        R[3][2],
        R[3][1],
        R[3][0] - be * g,
    )
)

guard = g + 15 * k * n / 2


def verify():
    # Both monic divisions, coefficient by coefficient.
    for A, B, C, H in [(Y, P, Q, R), (Q, D, W, V)]:
        for h0 in range(4):
            for j0 in range(9):
                expr = (
                    coeff(A, h0, j0)
                    - coeff(H, h0, j0)
                    - sum(
                        p0 * coeff(C, h0 - h1, j0 - j1)
                        for h1 in range(h0 + 1)
                        for j1, p0 in enumerate(B[h1])
                    )
                )
                assert s.expand(expr) == 0
    assert W[0][3] == 1 and s.expand(W[0][2] - a + 2 * q) == 0
    for h0 in (1, 2):
        assert not W[h0][3] and s.expand(W[h0][2] - P[h0][2]) == 0
    assert not any(W[3][2:]) and s.expand(fs[8] + 3 * g - 15 * k * n / 2 - 3) == 0
    assert s.expand(P[3][1] - g - (k * P[2][2] + n * P[1][2] - 2 * n * k)) == 0
    assert s.expand(guard - 1 - 10 * k * n + fs[8] / 3) == 0
    weights = (3, 6, 9, 3, 6, 7, 4, 1, 5, 2, -1, 4, 2, 0, 3, 3, 6, 8, 5, 2)
    poly = [s.Poly(f, *xx, *params) for f in fs]
    assert len(poly) == 15
    for h0, wt in zip(poly, (4, 10, 16, 19, 2, 8, 14, 17, 0, 3, 6, 9, 12, 15, 18)):
        assert {sum(a * b for a, b in zip(u, weights)) for u in h0.monoms()} == {wt}
        assert h0.total_degree() <= 7 and sum(abs(c) for c in h0.coeffs()) <= 400
    return poly


def reduced():
    """Eliminate v,w,g,r with constant signed pivots."""
    verify()
    sol = {}
    order = [(0, v, -1), (4, w, -1), (8, g, -3), (9, r, -2)]
    for idx, z, pivot in order:
        val = s.expand(fs[idx].subs(sol))
        assert val.diff(z) == pivot
        sol[z] = s.expand(-val.subs(z, 0) / pivot)
        assert not s.expand(val.subs(z, sol[z]))
    red = [
        s.expand(f0.subs(sol)) for idx, f0 in enumerate(fs) if idx not in {0, 4, 8, 9}
    ]
    assert len(red) == 11 and not any(
        f0.free_symbols - set(xx[:11] + params) for f0 in red
    )
    assert s.expand(guard.subs(sol) - 1 - 10 * k * n) == 0
    return red


if __name__ == "__main__":
    print("Both divisions, weights, and", len(reduced()), "remaining rows checked.")
