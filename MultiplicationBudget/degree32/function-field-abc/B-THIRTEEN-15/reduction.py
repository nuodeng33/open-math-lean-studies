"""B13 rows. Use rows for the five pure leading polynomials.
The separate W_4 equation is a + A*k + d*h = 0 at infinity.
"""

import sympy as S

if not __debug__:
    raise RuntimeError("Run with assertions.")

A, d, r, c, a, k, h = S.symbols("A d r c a k h")
C = [S.S.One, A, d, r, c]
half = S.S.Half


def power(p, N=13):
    y = [S.S.One]
    for j in range(1, N + 1):
        y.append(
            S.expand(
                sum(
                    ((1 + p) * i - j) * C[i] * y[j - i] for i in range(1, min(j, 4) + 1)
                )
                / j
            )
        )
    return y


def corrections(phi, psi, K, w):
    """K=[a,k,h] and w=[0,w1,w2,w3], in increasing powers of z."""

    def get(y, i):
        return y[i] if i >= 0 else S.S.Zero

    return [
        sum(
            x * y0 * get(psi, i + j - 1 + e)
            for i, x in enumerate(K)
            for j, y0 in enumerate(K)
        )
        + 2
        * sum(
            x * y0 * get(phi, i + j - 5 + e)
            for i, x in enumerate(K)
            for j, y0 in enumerate(w)
        )
        for e in range(3)
    ]


def normalized(f, g, phi, psi, a, k, h):
    R = 2 * f[7]
    P = 2 * (f[8] + A * f[7])
    Q = 2 * (f[9] + A * f[8] + d * f[7])
    w2 = P + h**2 / 4
    w1 = Q + k * h / 2 + 3 * A * h**2 / 8
    w = [0, w1, w2, R]
    K = [a, k, h]
    H = corrections(phi, psi, K, w)
    G = g[11]
    l = g[1] - 2 * A
    m = g[2] - 2 * A * g[1] + 3 * A**2 - 2 * d
    F = -2 * (g[13] + l * g[12] + m * G)
    return [
        R + a * A + k * d + h * r,
        w2 + a * d + k * r + h * c,
        w1 + a * r + k * c,
        2 * G + H[0] / 4,
        4 * F - H[2] - l * H[1] - m * H[0],
    ]


f, g = power(-half), power(half)
phi, psi = g[:3], power(3 * half, 5)
theta = power(-3 * half, 3)[3]
R = 2 * f[7]
P = S.expand(2 * (f[8] + A * f[7]))
Q = S.expand(2 * (f[9] + A * f[8] + d * f[7]))
G = g[11]
F = S.expand(
    -2 * (g[13] + (g[1] - 2 * A) * g[12] + (g[2] - 2 * A * g[1] + 3 * A**2 - 2 * d) * G)
)
rows = [S.expand(x) for x in normalized(f, g, phi, psi, a, k, h)]
V, Z, Y, D, B = rows
b = k + A * h
e = a + A * k + d * h
top = [S.expand(x.subs(a, -A * k - d * h)) for x in rows]


def rational_test():
    import sys
    from pathlib import Path

    sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "B-NINE-15"))
    from flint import fmpq
    from gate9 import Braw, Poly, X, expand, jac, shift

    C0 = Poly([2, 1, 1, 1, 1])
    U = Poly([3, 1, -2, 2, 1, -1, 1])
    n = fmpq(1)
    rho = fmpq(1)

    def wire(C0, U, W, rho):
        J, T0 = divmod(U, C0)
        K0, w = divmod(W, C0)
        theta = T0[3]
        assert theta
        e = w[3] / theta
        D0 = C0 + e
        B0 = (e * J - K0) / 2
        M = U - B0
        V0 = W - e * U + 2 * D0 * B0
        assert V0.degree() <= 2
        src = [
            D0[3],
            0,
            D0[2],
            0,
            D0[1],
            0,
            D0[0],
            M[5],
            0,
            M[4],
            M[3],
            0,
            M[2],
            0,
            M[1],
            0,
            M[0],
            0,
            B0[2],
            B0[1],
            n,
            B0[0],
            V0[2],
            V0[1],
            e * n,
            V0[0],
            rho,
        ]
        L = C0 * (U**2 - n * n * X + rho) + U * W
        O = n * W
        assert Braw(src) == [
            O[j // 2] if j % 2 else L[j // 2] for j in [3] + list(range(5, 31))
        ]
        return L, O, src, theta

    for sign in [-1, 0, 1]:
        W = Poly([2, 3, 1, 1, 1, 1, sign])
        L, O, src, th = wire(C0, U, W, rho)
        det = jac(src).det()
        shift0 = L[15] / 16
        C0a, Ua, Wa, L, O = [shift(x, shift0) for x in [C0, U, W, L, O]]
        rhoa = rho + shift0 * n * n
        L0, O0, _, th0 = wire(C0a, Ua, Wa, rhoa)
        assert (L0, O0, th0) == (L, O, th)
        K0, w = divmod(Wa, C0a)
        M = Ua + K0 / 2
        f0, g0 = expand(C0a, L)
        Mt = Poly(f0[6::-1])
        assert M == Mt
        # phi=sqrt(C/L) is the inverse of the normalized f-series.
        ph = [fmpq(1)]
        for i in range(1, 6):
            ph.append(-sum(f0[j] * ph[i - j] for j in range(1, i + 1)))
        ps = [
            sum(C0a[4 - j] * ph[i - j] for j in range(min(4, i) + 1)) for i in range(6)
        ]
        corr = corrections(ph, ps, [K0[i] for i in range(3)], [w[i] for i in range(4)])
        L1 = L + C0a * K0**2 / 4 + K0 * w / 2
        f1, g1 = expand(C0a, L1)
        assert f1[:7] == f0[:7]
        assert w == 2 * (Poly(g1[10::-1]) - C0a * M)
        assert all(8 * (g1[11 + i] - g0[11 + i]) == corr[i] for i in range(3))
        g2 = [S.Rational(str(z)) for z in g0]
        vals = normalized(
            [S.Rational(str(z)) for z in f0],
            g2,
            ph,
            ps,
            *[S.Rational(str(K0[i])) for i in range(3)],
        )
        sub = {A: C0a[3], d: C0a[2], r: C0a[1], c: C0a[0]}
        actual = [S.sympify(x).subs(sub) for x in vals]
        assert actual == [
            S.Rational(str(z)) for z in [O[3] / n, O[2] / n, O[1] / n, -(n**2), 0]
        ]
        assert rhoa == 2 * (g1[12] + g1[1] * g1[11]) + 2 * C0a[3] * n * n
        print("o6,o5,theta,det:", O[6], O[5], th, det)
        assert det and O[5]


def check():
    for q, j in zip(rows, [7, 8, 9, 11, 13]):
        assert all(
            sum(x * w for x, w in zip(idx, [1, 2, 3, 4, 6, 5, 4])) == j
            for idx in S.Poly(q, A, d, r, c, a, k, h).monoms()
        )
    b11 = [
        R + a * A + k * d,
        P + a * d + k * r,
        Q + a * r + k * c,
        2 * G + k * (4 * a + 3 * A * k) / 8,
        4 * F - 2 * (a - A * k) * R - 2 * k * P + k * k * theta,
    ]
    assert all(not S.expand(x.subs(h, 0) - y) for x, y in zip(rows, b11))
    rational_test()
    print(
        "Top weights, B11 specialization, direct elimination, gates and transverse ranks passed."
    )


if __name__ == "__main__":
    check()
