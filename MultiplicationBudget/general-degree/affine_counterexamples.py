"""Coefficient-level integer checks for AFFINE-COUNTEREXAMPLES.md."""

import sympy as sp

X = sp.Symbol("X")


def same(x, y):
    assert sp.expand(x - y) == 0


def matrix(cols, rows):
    polys = [sp.Poly(c, X) for c in cols]
    return sp.Matrix([[p.nth(i) for p in polys] for i in rows])


def det(cols, rows):
    return matrix(cols, rows).det(method="domain-ge")


def two_orbits():
    H = X**6 - 2 * X**4
    A = [1, X, X**2, X**3, H, X**8, X**9, X**10]
    same(X**3 * (X**3 - 2 * X), H)
    same((H + 4 * X**2) * X**2 + 2 * H, X**8)
    L, P, Q = X**8 + X**7, X**9 - X**7, X**10 + X**7
    B = [1, X, X**2, X**4, X**6, L, P, Q]
    same(X**6 * (X**2 + X), L)
    same(X * L - L, P)
    same(X * P + L, Q)
    F = X**10 + 2 * X**9 + 2 * X**8 - 2 * H + X**3 - 8 * X**2 - 33 * X
    G = F.subs(X, -X)
    C = 1089 * X**2 + 65 * H - 48 * X**8 - 84 * X**10
    same(F * G + C, X**20)
    cols = A + [g * v for g in (F, G) for v in A[1:7]] + [20 * X**19]
    same(cols[16], G * X**3)
    a = det(cols[:16] + cols[17:], range(20))
    assert a == -378880 and det(cols[:-1], range(20)) == 0
    print(
        "A: monomial at 20, minor",
        a,
        "without the translation",
        det(cols[:-1], range(20)),
    )

    def old(start, weights):
        return sum(v * B[i + start] for i, v in enumerate(weights))

    U = P + old(1, [3, -3, 2, 1, -2])
    V = L + old(1, [-3, -3, 3, 1])
    M = sp.expand(U * V + old(0, [1, -1, -1, 0, 2, 2, 1, 3]))
    N = old(1, [-2, -3, -1, -2, -2, -3, -1])
    C = old(0, [3, 0, -3, -1, -1, -1, -1, 1])
    Y = sp.expand((M + N) * (M - N) + C)
    assert sp.Poly(M, X).monic().degree() == 17 and M.coeff(X, 17) == 1
    assert sp.degree(Y, X) == 34 and Y.coeff(X, 34) == 1
    first = [V * w for w in B[1:6]] + [U * w for w in B[1:5]] + B
    last = (
        [2 * M * w for w in first]
        + [-2 * N * w for w in B[1:]]
        + B
        + [sp.diff(Y, X), X * sp.diff(Y, X) - 34 * Y]
    )
    assert all(sp.degree(w, X) < 34 for w in last)
    d1 = det(first, range(17))
    d2 = det(last, range(34))
    assert d1 == -6 and d2 == -228851587177512960
    print("B: 17 and 34 determinants", d1, d2)


def single_orbit():
    S = sorted(set(range(17)) - {6, 9, 11})
    built = {0, 1}
    for i in S[2:]:
        j = 2 if i in (7, 10, 12) else 1
        assert j in built and i - j in built
        built.add(i)
    assert len(built) == 14

    T = X**4
    U = T**4 + T**3
    W = T**4 - T**3 + T**2 - T + 1
    same(U * W - X**12, X**32)
    V = [X**i for i in S]
    assert matrix(V + [g * x for g in (U, W) for x in V[:-1]], range(32)).rank() == 32
    for residue, k in [(1, 2), (2, 1), (3, 2)]:
        L = [X**i for i in S if i % 4 == residue]
        assert L == [X**residue * T**j for j in range(4) if j != k]
        cols = L + [g * x for g in (U, W) for x in L]
        assert abs(det(cols[:7] + [cols[k + 6]], range(residue, 32, 4))) == 2
    print(
        "Single orbit: rank 32 at the monomial, three residue minors of absolute value 2."
    )

    A = X**14
    B = A + X + X**7 + X**13
    M = sp.expand(A * B)
    N = X**16 + X**5
    Y = sp.expand((M + N) * (M - N) + X**12)
    targets = sorted(set(range(28)) - set(S) - {14 + j for j in S if j < 14})
    assert targets == [6, 9, 11, 20, 23, 25]
    d1 = det([(B - A) * X**j for j in (2, 4, 5, 7, 10, 12)], targets)
    d2 = det(
        [sp.rem(w, M, X) for w in [N * f for f in V[1:]] + [sp.diff(Y, X)]],
        sorted(set(range(28)) - set(S)),
    )
    assert (d1, d2) == (1, -12)
    D = det(
        V
        + [-2 * N * x for x in V[1:]]
        + [2 * M * X**j for j in range(28)]
        + [sp.diff(Y, X)],
        range(56),
    )
    assert abs(D) == 3 * 2**43
    print(
        "Single orbit: reduced determinants",
        d1,
        d2,
        "full absolute determinant",
        abs(D),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    two_orbits()
    single_orbit()
    print("PASS")
