"""Exact quartic-displacement expansion checks from SEVEN-TEN.md."""

import random
from fractions import Fraction as Q

import sympy as S

from seven_upper import Qpoly, coeff, res, x

rng = random.Random(17)


def num():
    return rng.randint(-7, 7)


def check():
    H = x**8 + sum(num() * x**i for i in [6, 5, 4, 3, 2, 1])
    L = x**4 + num() * x**2 + num() * x
    H += (2 * L[2] - H[6]) * x**6
    T = H * L
    h = res(H / L)
    if not h:
        return False
    D = (H / L).pos()
    Y = T**3 * H + sum(num() * x**i for i in range(43) if i not in (42, 41, 39))

    def AC(H):
        T = H * L
        A = res(Y / (T**3)) / h
        W = (Y / (T**3) - H - A * (H / L)).pos()
        C = res(Y / (H * T**2)) / h
        return A, W, C - Q(3, 8) * res(W * W * L / H) / h

    A, W, I = AC(H)
    delta = num() * x**4 + num() * x**2 + num() * x
    assert AC(H + delta) == (A, W - 4 * delta, I)
    C = res(Y / (H * T**2)) / h
    g, alpha, beta, e0, z = [Q(num()) for _ in range(5)]
    if not z:
        z = Q(3)
    beta = Q(3)
    e0 = Q(4)
    z = Q(5)
    alpha = Q(2)
    AA = -Q(3, 2) - z / e0
    BB = AA - Q(3, 2)
    WW = (AA * L + BB * alpha * x) / beta
    H += (W - WW) / 4
    T = H * L
    A, W, I = AC(H)
    C = res(Y / (H * T**2)) / h
    assert W == WW
    g = A / 3
    B = H + W
    w = W[4]
    q2, q3 = (w * D - W)[2], (w * D - W)[1]
    eta = h * w * w - 2 * q2 * q3
    sig = res(W * L**2 / H)
    if not sig:
        return False
    f = A - g
    k = C - f * g
    c = f - 2 * g
    K = k - f * g + g * g
    d = -res(Y / (B * (T + g * H) * H)) / sig
    G0 = B * (T + g * H) + d * T
    Q0 = Y / G0
    q = Y / (G0**2)
    assert res(Q0 / H) == 0
    assert (res(q), q[-2], q[-3], res(q * D), res(q * W)) == (0, q2, q3, w * h, eta)
    assert res(B * q) == K * h
    assert [q[-5] + L[2] * q3 + L[1] * q2] == [-sig]

    def pi(F):
        return coeff(F - F[8] * H)

    V0 = L + alpha * x

    def full(s):
        r = s * V0
        e = s * s * e0
        j = s**3 * z
        zeta = -s * s * beta
        G = G0 + B * (r + e) + j

        def trial(J):
            QQ = Y / (G + J)
            rem = QQ.plus() - T**2 - f * T * H - k * H * H
            v = 0
            for i in [4, 2, 1]:
                term = rem[12 + i] * x**i
                v += term
                rem -= T * term
            v += -e - zeta
            rem += T * (e + zeta)
            u = 0
            for i in [4, 2, 1, 0]:
                term = rem[8 + i] * x**i
                u += term
                rem -= H * term
            R = T + g * H + r
            PP = T + (f - g) * H + v - r
            U = K * H + u - g * v - c * r - K * W
            Z = QQ.plus() - R * PP - B * U
            U += Z[8]
            Z = QQ.plus() - R * PP - B * U

            assert max([0, *Z]) <= 6, (Z, s, H, L)
            return coeff(Z), QQ

        rr = trial(0)[0]
        mat = S.Matrix.hstack(*(trial(x**i)[0] - rr for i in [4, 2, 1]))
        J = Qpoly(mat.inv() * (-rr))
        err, QQ = trial(J)
        assert err.is_zero_matrix
        return [QQ[-i] for i in range(1, 12)] + [J[i] for i in [4, 2, 1]]

    tt = S.Matrix([full(s) for s in range(7)])
    fit = S.Matrix([[s**j for j in range(7)] for s in range(7)]).inv() * tt
    rem = Q0.plus() - T**2 - f * T * H - k * H * H
    v = 0
    for i in [4, 2, 1]:
        term = rem[12 + i] * x**i
        v += term
        rem -= T * term
    N = v[2] - L[2] * v[4]
    Bq = q[-6] + L[2] * q[-4]
    a = B * q
    one = fit[2, 1]
    two = fit[3, 5] + L[2] * fit[3, 3]
    three = fit[4, 9] + H[6] * fit[4, 7]
    assert (
        fit[3, 1] == fit[4, 5] + L[2] * fit[4, 3] == fit[5, 9] + H[6] * fit[5, 7] == 0
    )
    M = (L * L / H)[-6] + L[2] * (L * L / H)[-4]
    J1 = Qpoly(fit[1, 11:14])
    assert J1[2] - L[2] * J1[4] == -2 * N
    p = B * B * Y / G0**3
    Ptrue = Qpoly(fit[2, 11:14])
    Ptest = (3 + AA) * L + (6 + BB) * alpha * x
    assert Ptrue == Ptest
    assert (p * V0**2)[-2] == N
    assert (p * V0)[-6] + L[2] * (p * V0)[-4] == N
    assert one == (
        -e0 * a[-2] - (3 + AA) * (Bq + L[1] * q3) - (6 + BB) * alpha * q3 - 3 * N
    )
    assert two == (
        -2 * e0 * N
        + (9 + 2 * BB) * alpha**2
        - z * Bq
        + (5 + 2 * AA) * M
        + (15 + 2 * AA + 2 * BB) * alpha * (L[1] - H[5])
    )
    assert three == (e0**2 * N - 3 * e0 * alpha**2)
    assert Bq == N - w * M - BB * alpha / beta * (L[1] - H[5])
    assert fit[2, 0] == -K * h * e0 - AA * (3 + AA) * h / beta
    assert fit[4, 8] == 0
    assert (
        fit[3, 2]
        == (5 + (2 + z / beta) * AA) * (2 * L[1] - H[5])
        + (15 + 2 * AA + (2 + z / beta) * BB) * alpha
    )
    return True


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    n = sum(check() for _ in range(10))
    print("Full lower chart checks", n)
    if n != 10:
        raise ArithmeticError("guard")
