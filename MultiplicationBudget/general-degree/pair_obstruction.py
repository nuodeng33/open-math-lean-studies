"""Independent head tests for two genuine outputs up to degree 24."""

from flint import arb, arb_mat

from one_direction import data, main


def division(A, B, n):
    R = []
    for i in range(n + 1):
        R.append((A[i] - sum(R[i - j] * B[j] for j in range(1, i + 1))) / B[0])
    return R


def root(A):
    R = [A[0]]
    for i in range(1, len(A)):
        R.append((A[i] - sum(R[j] * R[i - j] for j in range(1, i))) / 2)
    return R


def check(z):
    H, L, _T, _U, _V, _, _, _, _, _, G, F, _ = data(z)
    u, v, w, d, e = H[6], H[5], H[3], L[2], L[1]
    h = w - u * e - v * d + 2 * d * e
    guard = 2 * w + h - u * v
    g = [G[20 - i] for i in range(12)]
    f = [F[24 - i] for i in range(12)]
    R = division(f, g, 11)
    A, B, C, D, E, J = R[6:12]
    a = d - (D + d * B + e * A) / (2 * B)
    b = e - (D + d * B + e * A) / (2 * A)
    Q = [arb(1), arb(0), a, b] + [arb(0)] * 8
    W = root(division(g, Q, 9))
    k = W[9]
    m = -division(W, Q, 5)[5] / 2
    det = arb_mat(
        [
            [A, u - d - a, E + a * C + b * B],
            [B, v - e - b, J + a * D + b * C],
            [m, 0, k],
        ]
    ).det()
    for i, name in zip(
        (guard, A, B, D + d * B + e * A, a, b, k, m, det),
        ("guard", "A", "B", "den", "a", "b", "k", "m", "det"),
    ):
        print(name, i.str(18))
    assert abs(guard) > arb("0.9")
    assert abs(A) > arb("0.12") and abs(B) > arb("0.06")
    assert abs(det) > arb("0.0004")


def test_symbolic():
    from sympy import Poly, Rational, cancel, symbols

    x, u, v, w, s, t, k, a, b, c, j = symbols("X u v w s t k a b c j")
    H = x**8 + u * x**6 + v * x**5 + w * x**3
    T = x**12 + s * x**10 + t * x**9 + k * x**7 + a * x**6 + b * x**5 + c * x**3
    F = Poly(T * T + j * T * H, x).nth
    G = Poly(T * H, x).nth
    S, L = F(22) / 2, F(21) / 2
    K, J = F(19) / 2 - S * L, F(20) - S * S
    U, V = G(18) - S, G(17) - L
    W = G(15) - K - S * V - L * U
    A = (F(18) - L * L - J * (S + U)) / 2
    B = (F(17) - 2 * S * K - J * (L + V)) / 2
    C = (F(15) - 2 * S * B - 2 * L * A - J * (K + W + S * V + L * U)) / 2
    assert all(
        cancel(r - l) == 0
        for r, l in zip(
            (u, v, w, s, t, k, a, b, c, j), (U, V, W, S, L, K, A, B, C, J), strict=True
        )
    )
    print("independent monic reduced bases, all ten high entries verified symbolically")
    H = x**8 + x**3
    T = H * x**4
    f = Poly(T * T, x).nth
    g = Poly(T * (H + x**4 + x**2 + x), x).nth
    ff = [f(24 - i) for i in range(12)]
    gg = [g(20 - i) for i in range(12)]
    A, B, C, D, I, J = division(ff, gg, 11)[6:12]
    assert (A, B, C, D, I, J) == (-1, -1, 1, 1, 2, 3)
    a, b = -D / (2 * B), -D / (2 * A)
    Q = [Rational(1), Rational(0), a, b] + [0] * 8
    W = root(division(gg, Q, 9))
    k = W[9]
    m = -division(W, Q, 5)[5] / 2
    from sympy import Matrix

    det = Matrix(
        [[A, -a, I + a * C + b * B], [B, -b, J + a * D + b * C], [m, 0, k]]
    ).det()
    assert (k, m, det) == (-Rational(17, 512), -Rational(31, 32), Rational(31, 32))
    print("genuine chart residue k, m and determinant", k, m, det)


if __name__ == "__main__":
    test_symbolic()
    check(main()[1])
