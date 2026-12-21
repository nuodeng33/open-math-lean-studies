"""Exact witnesses and replay for first_triple.py, with SymPy and assertions."""

import sympy as s

import real_layers as rl
from first_triple import cubic_maps, t, v

x = rl.x


single_head = rl.single_head


def witness():
    L1, L2 = x**4, x**4 + x
    H = x**8 - 2 * x**3
    T = H * L1
    P = T * L2
    U = [L1, L2, x**2, H, T, P]
    fact = [
        [-1, 2, -2, 0, -2],
        [1, 1, 1, 1, -1],
        [-2, 1, -2, 1, 1],
        [2, -2, 1, 0, -1],
        [2, -2, 0, -2, -2],
        [-2, 2, -2, 1, -1],
    ]
    f = [s.Matrix(row + [1]) for row in fact]
    A = [(a * b.T + b * a.T) / 2 for a, b in zip(f[::2], f[1::2])]
    Q = (1 - t - v) * A[0] + t * A[1] + v * A[2]
    ker, _ = rl.pencil(U, [])
    assert len(ker) == 5 and all(M[:, -1].is_zero_matrix for M in ker)
    Mt, Mv, det = cubic_maps(Q, [M[:-1, :-1] for M in ker])
    assert det == s.Rational(-729, 16)

    k = s.eye(5)[:, 1]
    cen = Q[:-1, -1]
    R = cen * cen.T - Q[:-1, :-1]
    V = R[:, -1]
    p = V[-1]

    def image(M):
        r = s.expand((s.Matrix(U[:-1]).T * M * s.Matrix(U[:-1]))[0])
        for g in [P, T, H, x**4, x**2, x]:
            r = s.expand(r - r.coeff(x, s.degree(g, x)) * g)
        return [r.coeff(x, j) for j in (3, 5, 6)]

    F = s.Matrix(
        [image(k * k.T), image(k * V.T + V * k.T), image(V * V.T - p * R)]
    ).det()
    F = s.Poly(F, t, v, domain=s.QQ)
    assert F.total_degree() == 5
    z = sum((a * (Mt**i * Mv**j)[:1, :] for (i, j), a in F.terms()), s.zeros(1, 6))
    d = z.col_join(z * Mt).col_join(z * Mv)[:, 3:].det()
    assert d == s.Rational(10515029587, 15116544)
    print("witness", det, d)
    products = [s.expand((s.Matrix(U).T * M * s.Matrix(U))[0]) for M in A]
    assert (
        single_head(
            U, [products[0], products[1] - products[0], products[2] - products[0]]
        )
        == 3
    )

    D = rl.ordered(U + products)
    assert sorted(D) == [1, 2, 4, 8, 12, 16, 24, 28, 32]
    assert (
        single_head([D[i] for i in [1, 2, 4, 8, 12, 16]], [D[i] for i in [32, 28, 24]])
        == 3
    )
    g, h, j, k0 = [(s.Matrix(U).T * a)[0] for a in f[:4]]
    V0, V1 = s.expand(g * j - 2 * h * k0), s.expand(g * k0 + 2 * h * j)
    real = single_head(U, [products[2], V0 + products[2], V1 - 3 * products[2]])
    assert real == 1
    print("echelon and conjugate", 3, real)


def check():
    witness()
    for marks, expected in [
        ((), [1, 1, 3, 3, 1]),
        ((9,), [1, 1, 3, 2, 1]),
        ((6,), [1, 1, 2, 3, 1]),
    ]:
        W = rl.registers("12", marks=marks)
        for data in (W, [f + sum(W) for f in W][::-1]):
            result = rl.profile("12", data)
            print(marks, result, flush=True)
            assert [k for _, _, k in result] == expected


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
