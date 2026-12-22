"""Rational checks of the quartic slot model, its derivatives, and the original six and seven products.
No atlas data are required. Use Python >= 3.10 and python-flint.
"""

from random import Random

from flint import fmpq as Q
from flint import fmpq_poly as P

from quartic_power_check import ACTIVE, FACES, SIXS, SLOTS, Form, W, model

X = P([0, 1])
rng = Random(47000)


def rand():
    return Q(rng.choice([-9, -7, -5, -3, -1, 1, 3, 5, 7, 9]), 8)


def arithmetic():
    # Check signed integer divisions used for the dyadic upper bounds.
    from flint import fmpz_poly as Ip

    for d in (2, 3, W):
        z = Ip([k * d + q for k in (-40, -1, 0, 1, 30) for q in (-1, 0, 1)])
        rem = z - d * (z // d)
        assert all(abs(a) < d for a in rem.coeffs())


def setup(face, n):
    axis, sign = FACES[face]
    abc = [Q(rng.randint(-7, 7), 8) for _ in range(3)]
    abc[1] = abs(abc[1])
    abc[axis] = Q(sign)
    x = [rand() for _ in range(25 if n == 32 else 37)]
    root = rand()
    if n == 44:
        x[21] = root**2
    return x, root, abc


def free(p):
    return p.degree() <= 4 and p[3] == 0


def gates(Z, U, x, root, abc, mu, high, physical):
    A, B, _ = abc
    drop2, drop3, drop5 = high
    h, b, j, k, v = x[:5]
    s = 3 if len(x) == 25 else 4
    d = (drop2 - s * h) / (s - 1)
    e = (drop3 - s * v) / (s - 1)
    w = h * v + (drop5 + (s - 1) * d * e - drop2 * drop3) / s
    H = Z**2 + h * Z * U**2 + v * Z * U + w * U**3
    L = Z + d * U**2 + e * U
    T = (
        Z**3
        + (h + d) * Z**2 * U**2
        + (v + e) * Z**2 * U
        + (w + h * e + v * d) * Z * U**3
        + b * Z * U**2
        + j * Z * U
        + k * U**3
    )
    guard = w - h * e - v * d + 2 * d * e
    if not any(high):
        assert guard == (10 * h * v if s == 3 else 77 * h * v / 9)
    if physical:
        alpha, beta = (h + 1) / 2, (h - 1) / 2
        gate3 = (Z + alpha * U**2 + (alpha * v - w) * U) * (
            Z + beta * U**2 + (w - beta * v) * U
        )
        assert free(gate3 - H)
        b0 = b - h * d * A - v * e + h * h * d * mu
        j0 = j - h * d * B - w * d * mu + h * d * v * mu
        z0 = (w * d * A + e * b0 + d * j0 - h * d * mu * w - k) / guard
        gate4 = (H + z0 * Z + (b0 + (h - d) * z0) * U**2 + (j0 + (v - e) * z0) * U) * L
        assert free(gate4 - (z0 + h * d * mu) * H - T)

    if s == 3:

        def low(i):
            return x[i] * Z + x[i + 1] * U**2 + x[i + 2] * U + x[i + 3]

        M = T + x[6] * H + low(7)
        K = H + low(11)
        N = x[15] * H + low(16)
        gate5 = K * (M - N)
        return (gate5 + low(20)) * (M + N) + x[24] * K

    def v4(i):
        return x[i] * H + x[i + 1] * Z + x[i + 2] * U**2 + x[i + 3] * U

    M = T + v4(6)
    R = H + x[10] * Z + x[11] * U**2 + x[12] * U
    N = v4(13)
    K = v4(17)
    gate5 = (M + N + root * (R + K)) * (M - N + root * (R - K))
    gate6 = (M + N - root * (R + K)) * (M - N - root * (R - K))
    product = (gate5 - gate6) / (4 * root)
    F = (gate5 + gate6) / 2 + x[22] * product + x[23] * T + v4(24) + x[28]
    G = product + x[29] * T + v4(30) + x[34]
    gate7 = F * G
    return gate7 + x[35] * T + x[36] * H


def physical(face, n):
    slots0 = SIXS if n == 32 else SLOTS
    x, root, abc = setup(face, n)
    A, B, C = abc
    sig = rand()
    U = sig * X
    Q0 = (U**4 - A * U**2 - B * U - C) / sig**4
    assert Q0[4] == 1 and Q0[3] == 0
    for s in (-1, 1):
        scale = s * abs(rand())
        mu = scale * sig**4
        Z = Q0 / scale
        assert U**4 == mu * Z + A * U**2 + B * U + C
        for high in [(0, 0, 0), tuple(rand() for _ in range(3))]:
            out = gates(Z, U, x, root, abc, mu, high, True)
            # Repeated remainder modulo the monic original quartic.
            P0 = out
            slots = []
            for _ in range(n // 4 + 1):
                P0, rr = divmod(P0, Q0)
                slots.extend(
                    rr[l] * scale ** (len(slots) // 4) / sig**l for l in range(4)
                )
            assert not P0 and not any(slots[n + 1 :])
            assert [slots[i] for i in (n, n - 1, n - 2, n - 3, n - 5)] == [1, 0, *high]
            if not any(high):
                assert [slots[i] - int(i == 3) * x[5] for i in slots0] == model(
                    x, abc, zeta=mu
                )
            target = (Z ** (n // 4) + x[5] * U**3) * scale ** (n // 4)
            eta = (target % Q0)[3]
            assert eta / (sig**3 * x[5]) == scale ** (n // 4)
            assert target[n] == 1 and target[n - 1] == 0


def limit(face, n):
    slots0 = SIXS if n == 32 else SLOTS
    x, root, abc = setup(face, n)
    A, B, C = abc
    coeff = model(x, abc)
    rem = X**4 - A * X**2 - B * X - C
    errors = []
    # The residual equality has degree <=11 in Z. Twelve values test it identically.
    for p in range(12):
        Z = P([p])
        expected = (
            Z ** (n // 4)
            + x[5] * X**3
            + sum(
                r * Z ** (j // 4) * X ** (j % 4)
                for j, r in zip(slots0, coeff, strict=True)
            )
        )
        diff = (gates(Z, X, x, root, abc, 0, (0, 0, 0), False) - expected) % rem
        errors.append(diff)
        assert diff.degree() <= 2
        if p > 1:
            assert diff - errors[0] == p * (errors[1] - errors[0])
            assert errors[1] - errors[0] == P([errors[1][0] - errors[0][0]])

    def table(z):
        return Form(W * z.numerator // z.denominator)

    def check(form, value):
        assert abs(Q(form.p[0]) - W * value) <= form.e

    y, J = model(list(map(table, x)), list(map(table, abc)), jac=True)
    for a, b in zip(y, coeff, strict=True):
        check(a, b)
    # At fixed values of the other parameters each output has degree at most four.
    for k, i in enumerate(ACTIVE if n == 44 else [j for j in range(25) if j != 5]):

        def value(t, i=i):
            xx = x.copy()
            xx[i] += t
            return model(xx, abc)

        for row, w0, w1, w2, w3 in zip(J, *map(value, (-2, -1, 1, 2)), strict=True):
            der = (w0 - 8 * w1 + 8 * w2 - w3) / 12
            check(row[k], der)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    arithmetic()
    for n in (32, 44):
        for i in range(5):
            for _ in range(8):
                physical(i, n)
            limit(i, n)
        print(
            "degree",
            n,
            "on 160 physical programs with exact high slots and both scale signs",
        )
        print("5 limit identities via 60 polynomial specializations")
        print(5 * (n - 8) ** 2, "rational partial derivatives enclosed")
