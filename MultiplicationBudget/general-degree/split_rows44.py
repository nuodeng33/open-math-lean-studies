"""Independent slot checks for double split limits in the eighth-power chart."""

import sympy as s

from double_four44 import B, add, prod, sym, zero


def mixed(axis):
    w = axis
    perp = 3 - w
    c, d = s.symbols("c d")
    F = sym("f", (0, 1, 2, 4, 5, 6, 8, 12))
    F[8 + w] = c
    F[16] = 1
    G = sym("g", (0, 1, 2, 4, 5, 6, 8, 12))
    G[8 + w] = -c
    G[16] = 1
    Y = prod(F, G)
    zero(Y[20 + perp] - F[4 + perp] - G[4 + perp])
    zero(Y[15] - c * (G[4 + perp] - F[4 + perp]))
    S = {c: 0, G[5]: -F[5], G[6]: -F[6]}
    zero(Y[11].subs(S) + 2 * F[5] * F[6])
    zero(Y[7].subs(S) - F[5] * (G[2] - F[2]) - F[6] * (G[1] - F[1]))
    tau, eps = s.symbols("tau eps")
    c0, v, alpha, bet = s.symbols("c0 v alpha beta")
    H = {8: 1, 4 + w: eps * v}
    T = {12: 1, 8 + w: -eps * v / 3, 4 + w: -d / 3}
    E = {4: alpha, w: d - tau * c}
    V = {4: bet, w: (1 - 2 * tau) * c}
    P = add(
        (1, prod(H, H)),
        (1, prod(V, H)),
        (c0, T),
        (eps, prod(T, add((1 - 2 * tau, H), (1, E)))),
    )
    if w == 1:
        R = 1
    else:
        R = B
    zero(
        s.expand(P[4 + perp]).coeff(eps, 1)
        - R * ((1 - 2 * tau) * c * v - d * (d - tau * c) / 3)
    )


def tangent():
    x, y, t = s.symbols("x y t")
    l, u, v = s.symbols("l u v")
    X = {16: 1, 2: v, 1: u, 0: l}
    Y = {16: 1, 2: -v, 1: -u, 0: -l}
    M = sym("A", (0, 1, 2, 4, 5, 6, 8, 12, 16))
    M[20] = t
    M[10] = x
    M[9] = y
    N = sym("B", (0, 1, 2, 4, 5, 6, 8, 12, 16))
    N[20] = -t
    N[10] = -x
    N[9] = -y
    D = add((1, prod(X, N)), (1, prod(Y, M)))
    zero(D[22] - M[6] - N[6] + 2 * t * v)
    zero(D[21] - M[5] - N[5] + 2 * t * u)
    zero(D[11] + 2 * v * y + 2 * u * x)
    zero(D[7] - v * (N[5] - M[5]) - u * (N[6] - M[6]))


def odd():
    a, c, d, f, W, Z = s.symbols("a c d f W Z")
    L = f + c * W
    P = L**2 / 2
    sig3 = 2 * L
    del3 = a + (c - 2 * d / 3) * W
    sig1 = L * del3
    del1 = L**2
    coeff = s.expand(
        (Z**4 + P) * (sig3 * Z**3 + sig1 * Z)
        - L * Z**2 * (2 * Z**5 + del3 * Z**3 + del1 * Z)
    )
    zero(coeff - Z * P * sig1)
    asum, adif, g, p, h, j, R = s.symbols("asum adif g p h j R")
    z = s.expand(
        (Z**4 + P) * (asum * Z**3 + (g + p * W) * Z)
        - L * Z**2 * (adif * Z**3 + (h + j * W) * Z)
        + R * (Z**3 - d * Z * W / 3)
    )
    indices = ((7, 0), (5, 0), (5, 1), (3, 0), (3, 1), (3, 2), (1, 3))
    jac = s.Matrix([z.coeff(Z, i).coeff(W, k) for i, k in indices]).jacobian(
        (asum, adif, g, p, h, j, R)
    )
    det = s.factor(jac.det())
    print("Seven odd rows have determinant", det)
    zero(2 * det + c**5)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    mixed(1)
    mixed(2)
    tangent()
    odd()
    print(
        "Mixed rows, transverse coefficient, flat derivative and odd subsystem checked"
    )
