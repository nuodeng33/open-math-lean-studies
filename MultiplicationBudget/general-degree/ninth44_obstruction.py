"""Check the rank obstruction for lower pure powers in the common-TH chart."""

from collections import defaultdict

import sympy as sp

mu, A, B, C = sp.symbols("mu A B C")


def product(*factors):
    # Expand over Z, then reduce high powers of U in descending order.
    out = {(0, 0): sp.Integer(1)}
    for factor in factors:
        r = defaultdict(int)
        for (i, j), u in out.items():
            for n, v in factor.items():
                r[i + n // 4, j + n % 4] += u * v
        out = r
    for j in range(max(q for _, q in out), 3, -1):
        for i, w in tuple(out):
            if w == j:
                a = out.pop((i, w))
                out[i, j - 2] += A * a
                out[i, j - 3] += B * a
                out[i, j - 4] += C * a
                out[i + 1, j - 4] += mu * a
    return defaultdict(int, {4 * i + j: v for (i, j), v in out.items()})


def add(*terms):
    r = defaultdict(int)
    for q, X in terms:
        for i, u in X.items():
            r[i] += q * u
    return r


def zero(z):
    assert sp.expand(z) == 0


def check(which):
    h, v, b, j, k = sp.symbols("h v b j k")
    if which == 1:
        h = sp.Integer(0)
    if which == 2:
        v = sp.Integer(0)
    T = {12: 1, 10: -h / 3, 9: -v / 3, 7: -h * v / 3, 6: b, 5: j, 3: k}
    H = {8: 1, 6: h, 5: v, 3: 7 * h * v / 3}
    Z = {4: 1}
    U = {1: 1}
    U2 = {2: 1}
    old = T, H, Z, U2, U, {0: 1}

    def lin(coeffs, vec):
        return add(*zip(coeffs, vec, strict=True))

    d, d2, m, t, r, u, l = sp.symbols("d d2 m t r u l")
    rho, sigma, pi = sp.symbols("rho sigma pi")
    if which == 0:
        dr, du, dl = rho, sigma, pi
    else:
        dr, du, dl = -d, -7 * h * d / 3, -7 * v * d / 3

    def V(index):
        delta = 2 - index
        S = lin((d2 + delta * d, *sp.symbols(f"s{index}_0:3")), old[1:5])
        R = lin((r + delta * dr, u + delta * du, l + delta * dl), old[2:5])
        return product(add((1, T), (1, S)), add((1, H), (1, R)))

    V1, V2 = V(1), V(2)
    F = add((m, V1), (-m, V2), (1, lin(sp.symbols("a0:6"), old)))
    G = add((t, V1), (1 - t, V2), (1, lin(sp.symbols("g0:6"), old)))
    if which == 0:
        zero(F[16] - m * (d + rho))
        zero(F[14] - m * (2 * h * d - h * rho / 3 + sigma))
        zero(F[13] - m * (2 * v * d - v * rho / 3 + pi))
        zero(
            F[11].subs({rho: -d, sigma: -7 * h * d / 3, pi: -7 * v * d / 3})
            - 77 * m * d * h * v / 9
        )
        return
    for i in (16, 15, 14, 13, 11):
        zero(F[i])
    Y = product(F, G)
    K = product(T, T, G)
    K = add((1, K), (-K[40], product(G, G)))
    if which == 1:
        zero(Y[30] - F[10])
        zero(Y[27] - F[7] - 2 * v * F[10] / 3)
        zero(K[38] - (3 * b + u - 2 * v**2 / 3))
        zero(K[35] - (3 * k + b * v - u * v + 8 * v**3 / 27))
        zero(F[7] - v * F[10] + m * d * (16 * v**3 + 12 * v * b + 9 * k) / 9)
        z = Y[27] - 5 * v * Y[30] / 3
        z = z.subs({b: 2 * v**2 / 9 - u / 3, k: 4 * u * v / 9 - 14 * v**3 / 81})
        zero(z + 154 * m * d * v**3 / 81)
    else:
        zero(Y[29] - F[9])
        zero(Y[27] - F[7] - 2 * h * F[9] / 3)
        zero(K[37] - (3 * j + l - 2 * B * h**2 / 3))
        zero(K[35] - (3 * k + j * h - l * h + 8 * B * h**3 / 27))
        zero(F[7] - h * F[9] + m * d * (16 * B * h**3 + 12 * h * j + 9 * k) / 9)
        z = Y[27] - 5 * h * Y[29] / 3
        z = z.subs({j: 2 * B * h**2 / 9 - l / 3, k: 4 * l * h / 9 - 14 * B * h**3 / 81})
        zero(z + 154 * m * d * B * h**3 / 81)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for which in range(3):
        check(which)
    print(
        "common-TH limit: upper four equations and both forced slot-27 values checked for symbolic mu,A,B,C"
    )
