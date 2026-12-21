"""Sample exact Laurent identities in SEVEN-UPPER.md. Requires SymPy."""

import random
from fractions import Fraction as Q

import sympy as S

rng = random.Random(17)


def num():
    return rng.randint(-7, 7)


class P(dict):
    def __missing__(self, k):
        return Q(0)

    def __add__(self, b):
        if not isinstance(b, P):
            b = P({0: b})
        return P({i: self[i] + b[i] for i in self.keys() | b.keys() if self[i] + b[i]})

    __radd__ = __add__

    def __mul__(self, b):
        if not isinstance(b, P):
            b = P({0: b})
        C = P()
        for i, u in self.items():
            for j, v in b.items():
                C[i + j] += u * v
        return C + 0

    __rmul__ = __mul__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return b + (-self)

    def __pow__(self, n):
        if not n:
            return P({0: 1})
        return self * self ** (n - 1)

    def __truediv__(self, b):
        if not isinstance(b, P):
            return self * Q(1, b)
        q = P()
        D = P(self)
        k = max(b)
        assert b[k] == 1
        for j in range(max([0, *D]) - k, -20, -1):
            if not D[j + k]:
                continue
            v = q[j] = D[j + k]
            for i, u in b.items():
                D[i + j] -= v * u
        return q

    def plus(self):
        return P({i: v for i, v in self.items() if i >= 0})

    def pos(self):
        return P({i: v for i, v in self.items() if i > 0})


x = P({1: Q(1)})


def res(f):
    return f[-1]


def coeff(f):
    return S.Matrix([f[i] for i in [6, 5, 3]])


def Qpoly(v):
    return sum(Q(a) * x**i for a, i in zip(v, [4, 2, 1]))


def check():
    H = x**8 + sum(num() * x**i for i in [6, 5, 4, 3, 2, 1])
    L = x**4 + num() * x**2 + num() * x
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

    V0 = x * x + alpha * x
    P0 = -6 * alpha / h * D + beta * W
    m = P0[4]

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
    preds = [
        -K * h * e0 + 2 * alpha * (c + 3 * w) - beta * eta,
        2 * (c * e0 + m) - z * q2,
        2 * alpha * (c * e0 + m) - z * q3,
        e0 * (c * e0 + 2 * m),
        2 * c * e0 * (V0 / L)[-5] + 2 * (V0 * P0 / H)[-5] - z * q[-5],
        -c * L[2] * e0**2 + 2 * e0 * (P0[2] - H[6] * m) + 2 * z,
        -c * L[1] * e0**2 + 2 * e0 * (P0[1] - H[5] * m) + 2 * alpha * z,
        2 * e0 * z,
        e0**2 * (2 * c * L[1] * L[2])
        + 2 * e0 * (m * (2 * L[1] * L[2] - h) + beta * (q2 * H[5] + q3 * H[6]))
        - 2 * z * (H[5] + alpha * H[6])
        - 6 * e0 * alpha,
        -2 * e0 * z * H[6] - 3 * e0**2,
        -2 * e0 * z * H[5] - 3 * e0**2 * alpha,
    ] + [P0[i] for i in [4, 2, 1]]
    for i, (order, v) in enumerate(
        zip([2, 3, 3, 4, 3, 4, 4, 5, 4, 5, 5, 2, 2, 2], preds)
    ):
        assert all(fit[j, i] == 0 for j in range(order + 1, 7)), (i, fit[:, i])
        assert fit[order, i] == v, (i, fit[order, i], v)
    # Independent test of the first nonautomatic row (6).
    a = B * q
    p = B * B * Y / G0**3
    b = B * Y / G0**3
    ll = B**3 * Y / G0**4

    def del3(F):
        return F[-3] - alpha * F[-2]

    def del7(F):
        return F[-7] - alpha * F[-6] + (L[1] - alpha * L[2]) * F[-4]

    ratio = 2 * e0 * beta / z
    pred = del7(2 * e0 * p * V0 + 2 * b * V0 * P0 - z * q - ll * V0**3) - ratio * del3(
        -e0 * a - q * P0 + p * V0 * V0
    )
    assert fit[4, 6] - alpha * fit[4, 5] + (L[1] - alpha * L[2]) * fit[
        4, 3
    ] == ratio * (fit[3, 2] - alpha * fit[3, 1])
    assert (
        fit[3, 6]
        - alpha * fit[3, 5]
        + (L[1] - alpha * L[2]) * fit[3, 3]
        - ratio * (fit[2, 2] - alpha * fit[2, 1])
        == pred
    )
    return True


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    n = sum(check() for _ in range(8))
    if n != 8:
        raise ArithmeticError("a guard failed")
    print("Exact full Laurent checks:", n)
    print("PASS")
