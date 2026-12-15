"""B-ELEVEN: test the readout and elimination independently at rational inputs."""

import sys
from pathlib import Path

from flint import fmpq as Q
from flint import fmpq_poly as Poly

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "B-SEVEN-15"))
from gate import Braw, X, jac, shift

if not __debug__:
    raise RuntimeError("Use assertions")


def wire(C, U, W, n, rho):
    J, rem = divmod(U, C)
    theta = rem[3]
    k, s = divmod(W, C)
    e = s[3] / theta
    D = C + e
    N = (e * J - k) / 2
    M = U - N
    V = W - e * U + 2 * D * N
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
        N[2],
        N[1],
        n,
        N[0],
        V[2],
        V[1],
        n * e,
        V[0],
        rho,
    ]
    L = C * (U**2 - n * n * X + rho) + U * W
    O = n * W
    assert [
        O[j // 2] if j % 2 else L[j // 2] for j in [3] + list(range(5, 31))
    ] == Braw(src)
    return src, L, O, theta


def expand(C, L):
    f = [Q(1)]
    for i in range(1, 14):
        f.append(
            (
                L[16 - i]
                - sum(
                    C[4 - j] * f[l] * f[i - l - j]
                    for j in range(min(i, 4) + 1)
                    for l in range(i - j + 1)
                    if l < i and i - j - l < i
                )
            )
            / 2
        )
    g = [sum(C[4 - j] * f[k - j] for j in range(min(k, 4) + 1)) for k in range(14)]
    return f, g


def test(C, U, W, n, rho):
    src, L, O, theta = wire(C, U, W, n, rho)
    alpha = L[15] / 16
    C, U, W, L, O = [shift(z, alpha) for z in (C, U, W, L, O)]
    rho += alpha * n * n
    assert wire(C, U, W, n, rho)[1:] == (L, O, theta)
    u = O[4]
    h = O[5]
    A, d, r = C[3], C[2], C[1]
    f, g = expand(C, L)
    R = 2 * f[7]
    P = 2 * (f[8] + A * f[7])
    B = 2 * (f[9] + A * f[8] + d * f[7])
    G = g[11]
    F = -2 * (
        g[13] + (g[1] - 2 * A) * g[12] + (g[2] - 2 * A * g[1] + 3 * A * A - 2 * d) * G
    )
    a = u - A * h
    k = Poly([a, h]) / n
    assert (
        theta
        == L[13] / 2 - 3 * A * L[14] / 4 - 35 * A**3 / 16 + 15 * A * d / 4 - 3 * r / 2
    )
    assert (
        O[3] == n * R + a * A + h * d
        and O[2] == n * P + a * d + h * r
        and O[1] == n * B + a * r + h * C[0]
    )
    assert not n**4 + 2 * G * n**2 + h * (4 * u - A * h) / 8
    assert 4 * n * n * F == 2 * n * ((a - A * h) * R + h * P) - h * h * theta
    adj1 = 2 * h * u - g[1] * h * h
    adj2 = u * u + 2 * h * O[3] - g[1] * adj1 - g[2] * h * h
    adj3 = 2 * h * O[2] + 2 * u * O[3] - g[1] * adj2 - g[2] * adj1 - g[3] * h * h
    assert (
        adj3 + (g[1] - 2 * A) * adj2 + (g[2] - 2 * A * g[1] + 3 * A * A - 2 * d) * adj1
        == 2 * n * ((a - A * h) * R + h * P) - h * h * theta
    )
    assert Poly(f[6::-1]) == U + k / 2
    assert W - k * C == 2 * (Poly(g[10::-1]) + h * h / (8 * n * n) - C * (U + k / 2))
    assert (
        rho
        == 2 * (g[12] + adj2 / (8 * n * n) + g[1] * (G + adj1 / (8 * n * n)))
        + 2 * A * n * n
    )
    det = jac(src).det()
    print("T, theta, h, u, v and full determinant:", L[13], theta, h, u, O[3], det)
    assert L[13] and det


if __name__ == "__main__":
    for s in [-1, 0, 1]:
        test(
            Poly([2, 1, 1, 1, 1]),
            Poly([3, 1, -2, 2, 1, -1, 1]),
            Poly([2, 3, 1, 1, 1, s]),
            Q(1),
            Q(1),
        )
