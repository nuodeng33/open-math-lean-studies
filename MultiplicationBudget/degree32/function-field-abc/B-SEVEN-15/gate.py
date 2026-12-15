"""Direct inverse, finite identities and one full transverse determinant."""

from flint import fmpq as Q
from flint import fmpq_mat as Mat
from flint import fmpq_poly as Poly

if not __debug__:
    raise RuntimeError("Assertions are needed")
from math import comb

X = Poly([0, 1])


def Braw(u):
    A, B, d, h, r, s, c = u[:7]
    v, w, j, l, k, i, g, f, e, b = u[7:17]
    q, N4, N2, N1, N0, V4, V2, V1, V0, rho = u[17:]
    D = X**8 + A * X**6 + B * X**5 + d * X**4 + h * X**3 + r * X**2 + s * X + c
    M = (
        X**12
        + v * X**10
        + w * X**9
        + j * X**8
        + (h + A * w + B * v - 2 * A * B) * X**7
        + Poly([b, e, f, g, i, k, l])
    )
    N = q * D + Poly([N0, N1, N2, 0, N4])
    V = Poly([V0, V1, V2, 0, V4])
    Y = D * (M * M - N * N) + (M + N) * V + rho * D
    return [Y[j] for j in [3] + list(range(5, 31))]


def jac(c):
    # In any single source variable Braw has degree at most 3.
    rows = []
    for j in range(27):
        v = [Q(0)] * 27
        for i, k in [(1, 8), (2, -1)]:
            a, b = c.copy(), c.copy()
            a[j] += i
            b[j] -= i
            v = [r + k * (x - y) for r, x, y in zip(v, Braw(a), Braw(b))]
        rows.append([a / 12 for a in v])
    return Mat(rows).transpose()


def wire(C, U, W, n, rho):
    J, rem = divmod(U, C)
    theta = rem[3]
    e = W[3] / theta
    D = C + e
    B = e * J / 2
    M = U - B
    V = W - e * U + 2 * D * B
    assert V.degree() <= 2
    src = [
        D[3],
        Q(0),
        D[2],
        Q(0),
        D[1],
        Q(0),
        D[0],
        M[5],
        Q(0),
        M[4],
        M[3],
        Q(0),
        M[2],
        Q(0),
        M[1],
        Q(0),
        M[0],
        Q(0),
        B[2],
        B[1],
        n,
        B[0],
        V[2],
        V[1],
        n * e,
        V[0],
        rho,
    ]
    L = C * (U * U - n * n * X + rho) + U * W
    O = n * W
    assert [
        O[j // 2] if j % 2 else L[j // 2] for j in [3] + list(range(5, 31))
    ] == Braw(src)
    return src, L, O, theta


def shift(L, b):
    return Poly(
        [
            sum(L[j] * comb(j, i) * (-b) ** (j - i) for j in range(i, L.degree() + 1))
            for i in range(L.degree() + 1)
        ]
    )


def test(C, U, W, n, rho):
    src, L, O, theta = wire(C, U, W, n, rho)
    alpha = L[15] / 16
    C, U, W, L, O = [shift(q, alpha) for q in (C, U, W, L, O)]
    rho += alpha * n * n
    assert wire(C, U, W, n, rho)[1:] == (L, O, theta)
    assert not L[15] and L[16] == 1
    f = [Q(1)]
    for i in range(1, 14):
        f.append(
            (
                L[16 - i]
                - sum(
                    C[4 - j] * f[k] * f[i - k - j]
                    for j in range(min(i, 4) + 1)
                    for k in range(i - j + 1)
                    if k < i and i - j - k < i
                )
            )
            / 2
        )
    g = [sum(C[4 - j] * f[k - j] for j in range(min(k, 4) + 1)) for k in range(14)]
    assert U == Poly(f[6::-1])
    assert 2 * (Poly(g[10::-1]) - C * U) == W
    A, d = C[3], C[2]
    G = g[11]
    R = 2 * f[7]
    P = 2 * (f[8] + A * f[7])
    V = 2 * (f[9] + A * f[8] + d * f[7])
    F = -2 * (
        g[13] + (g[1] - 2 * A) * g[12] + (g[2] - 2 * A * g[1] + 3 * A * A - 2 * d) * G
    )
    assert R == W[3] and n == O[3] / R
    assert n * P == O[2] and n * V == O[1] and not F
    assert not (2 * G * R**2 + O[3] ** 2)
    assert rho == 2 * (g[12] + g[1] * G) + 2 * A * n * n
    det = jac(src).det()
    print("T, theta, o3 and full determinant:", L[13], theta, O[3], det)
    assert L[13] and det


if __name__ == "__main__":
    for s in [-1, 1]:
        test(
            Poly([2, 1, 1, 1, 1]),
            Poly([3, 1, -2, 2, 1, -1, 1]),
            Poly([2, 3, 1, s]),
            Q(1),
            Q(1),
        )
