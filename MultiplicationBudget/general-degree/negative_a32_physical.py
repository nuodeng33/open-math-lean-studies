"""Exercise the actual six real products and the two orderings of the transverse axes.
The rational targets are manufactured by choosing the four dependent low
coefficients in the rank-one condition. These checks test the recovery identities.
"""

from random import Random

from flint import fmpq as Q
from flint import fmpq_poly as Poly

x = Poly([0, 1])
rng = Random(67)


def r():
    return Q(rng.choice([-4, -3, -2, -1, 1, 2, 3, 4]), rng.randint(1, 6))


def free(p):
    return p.degree() <= 4 and p[3] == 0


def strip(p):
    return p - sum((p[k] * x**k for k in (0, 1, 2, 4)), Poly([]))


def trial(swapped):
    alpha, beta = r(), r()
    c2, c1 = r(), r()
    scale = alpha * beta
    l = x**4 + c2 * x**2 + c1 * x
    U = alpha * x ** (1 + swapped)
    V = beta * x ** (2 - swapped)
    H = U * V

    def slot(P, i):
        j, k = divmod(i, 4)
        for _ in range(j):
            P = P // l
        R = P % l
        return R[[0, 1 + swapped, 2 - swapped, 3][k]] / [1, alpha, beta, scale][k]

    def clean(P):
        return P - slot(P, 4) * l - slot(P, 2) * V - slot(P, 1) * U - slot(P, 0)

    S = l**4 + sum(r() * x**i for i in range(15))
    R = sum(r() * x**i for i in range(12, 16))
    a, b, ell, g, A, W, lam = [r() for _ in range(7)]
    sq = r()
    K = sq * sq
    p0, q0 = slot(S, 14) - 4 * a, slot(S, 13) - 4 * b
    e = l + a * V + b * U
    D = clean(S // e)
    Z = clean(S // (e**2))
    T = slot(S % e**3, 11)
    B = slot(S % e**2, 7)
    L = ell * T - (K * B + slot(R, 15)) / 2
    m = L - q0 * A - p0 * W
    z = L + b * A + a * W
    Qv = A * V * l + W * U * l + z * H
    F = K * D - ell * Z + Qv
    J = F**2 // S
    delta = F**2 - J * S + K * R
    assert delta.degree() <= 14
    Q0 = (
        g * e
        + (K**3 * p0 / 8 - slot(delta, 14) / 2) * V
        + (K**3 * q0 / 8 - slot(delta, 13) / 2) * U
    )
    phi = J / 2 + g - K**3 / 8
    R0 = K**3 * R - 2 * K**2 * S * phi - K * phi**2 + (K * F + Q0) ** 2
    assert R0.degree() <= 12
    if not m:
        return False
    gamma = m / (2 * A * W)
    y12 = R0[12]
    pi8 = (lam / gamma - ell * y12) / K
    target = y12 * D + pi8 * Z + (lam + y12) / K * Qv
    assert (target - R0).degree() < 12
    R += (target - R0) / K**3
    Y = S**2 + R
    C = strip(Z + gamma * Qv)
    omega = (K * D[8] - ell - 1 / gamma) / K
    T12 = strip(D - D[8] * Z - omega * gamma * Qv)
    M = S + phi / K
    N = (K * F + Q0) / (K * sq)
    assert Y == M * M - N * N + target / K**3
    assert free(target - y12 * T12 - (D[8] * y12 + pi8) * C)
    assert free(N - sq * T12 - N[8] * C)
    assert C[8] == 1 and C[7] == 0 and T12[8] == 0 and T12[12] == 1
    assert T12[11] == 0 and M[16] == 1
    V4 = T12 - C * (x**4 + (T12[10] - C[6]) * x**2 + (T12[9] - C[5]) * x)
    V5 = M - (T12 + omega * C) * e - (D[8] - omega) * T12
    assert V4.degree() <= 8 and not V4[7]
    assert V5.degree() <= 8 and not V5[7]

    def guard(k, zeta):
        return C[3] - C[6] * zeta - C[5] * k + 2 * k * zeta

    hp = guard(T12[10] - C[6], T12[9] - C[5])
    hL = guard(e[2], e[1])
    assert hp == scale * (T + 2 * gamma * (q0 * A + p0 * W) + 6 * A * W * gamma**2)
    assert hL == scale * (T + gamma * L)
    if not hp or not hL:
        return False
    # Products 1 and 2 are x^2 and its square.
    delta = C[6] * C[5] / 4 - C[3] / 2
    G3 = (x**4 + (C[6] / 2 + 1) * x * x + (C[5] / 2 + delta) * x) * (
        x**4 + (C[6] / 2 - 1) * x * x + (C[5] / 2 - delta) * x
    )
    assert free(G3 - C)

    def step(G, k, zeta, P):
        low = P - P[8] * C
        t = (zeta * low[6] + k * low[5] - low[3]) / guard(k, zeta)
        add = (
            t * x**4
            + (low[6] - (k - C[6]) * t) * x * x
            + (low[5] - (zeta - C[5]) * t) * x
        )
        return (G + add) * (x**4 + k * x * x + zeta * x) + (P[8] - t) * C

    G4 = step(C, T12[10] - C[6], T12[9] - C[5], V4)
    assert free(G4 - T12)
    G5 = step(T12 + omega * C, e[2], e[1], V5) + (D[8] - omega) * T12
    assert free(G5 - M)
    G6 = (M - N) * (M + N)
    assert free(Y - G6 - (y12 * T12 + (D[8] * y12 + pi8) * C) / K**3)
    return True


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for kind in (0, 1):
        passed = sum(trial(kind) for i in range(120))
        assert passed >= 115
        print("ordering", kind, "genuine six-product checks", passed)
