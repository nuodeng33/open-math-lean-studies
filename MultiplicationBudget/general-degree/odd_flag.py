"""Integer certificates for the first odd variation of actual programs.

Python standard library. Each input seed is in units of 10^-15.
The multiplication rule is in R[X,eps]/(eps^2-omega), represented by
even coefficients plus eps times the odd coefficients.
"""

from pathlib import Path

from dyadic_chart import J0, J1, UNIT, Box, Jet, Poly, refine, verify

if not __debug__:
    raise RuntimeError("enable assertions")


def power(i):
    return Poly([J0] * i + [J1])


def multiply(u, v, omega=J0):
    coeff = [J0] * (len(u.c) + len(v.c) - 1)
    for i, x in enumerate(u.c):
        for j, y in enumerate(v.c):
            if i % 2 and j % 2:
                if omega is not J0:
                    coeff[i + j] = coeff[i + j] + x * y * omega
            else:
                coeff[i + j] = coeff[i + j] + x * y
    return Poly(coeff)


def raw(x, omega=J0):
    def product(u, v):
        return multiply(u, v, omega)

    n = len(x) + 1
    assert n in (44, 56)
    ne = 31 if n == 44 else 41
    h, a, b = x[:3]
    v, w, e, j, k = x[ne : ne + 5]
    d = a - h
    H = power(8) + power(6) * h + power(5) * v + power(3) * w
    T = (
        power(12)
        + power(10) * a
        + power(9) * (v + e)
        + power(7) * (w + v * d + h * e)
        + power(6) * b
        + power(5) * j
        + power(3) * k
    )
    U = [H, power(4), power(2)]
    V = [T, *U, power(0)]
    i, l = 3, ne + 5

    def form(W):
        nonlocal i, l
        val = power(1) * x[l]
        l += 1
        for m in W:
            val = val + m * x[i]
            i += 1
        return val

    M = T + form(U)
    R = H + form(U[1:])
    N = form(U)
    K = form(U)
    assert i == 14
    kappa = x[i]
    i += 1
    A = product(M, M) - product(N, N) + (product(R, R) - product(K, K)) * kappa
    B = product(M, R) - product(N, K)
    F = A + form([B, *V])
    G = B + form(V)
    Y = product(F, G) + form(V)
    if n == 56:
        D = T + form([*U, power(0)])
        Y = product(Y, D) + form([A, B, H, power(4), power(2), power(0)])
    assert i == ne and l == len(x)
    assert len(Y.c) == n + 1 and Y[n].v.c == UNIT and not Y[n].v.r and not Y[n].d
    assert Y[n - 1].v.bound() == 0
    return Y, w - h * e - v * d + d * e + d * e


def run(line):
    n, fix, *raw_seed = map(int, line.split())
    assert len(raw_seed) == n - 1 and abs(fix) == 1

    def test(x):
        y, _ = raw(x)
        # Keep all rows other than n-3, replace that row with a fixed scale.
        z = y.c[: n - 1]
        z[n - 5] = z[n - 5] - J1
        z[n - 3] = x[24] - (J1 if fix == 1 else -J1)
        return Poly([*z, J1])

    center = refine(test, [i * UNIT // 10**15 for i in raw_seed], 5)
    print("degree", n, "fixed coordinate 24 =", fix)
    verify(test, center, 52, 18, 140, 2)
    z = [Jet(Box(a, UNIT >> 52), {}) for a in center]
    y, guard = raw(z)
    t = y[n - 3].v
    assert t.c - t.r > UNIT // 2 and t.c + t.r < 2 * UNIT
    assert z[14].v.c - z[14].v.r > UNIT // 2
    assert abs(guard.v.c) - guard.v.r > UNIT // 64
    print("omitted row in (1/2,2), kappa>1/2, absolute guard>1/64")

    def mapping(z, omega):
        val, guard = raw(z, omega)
        return val.c[: n - 1], [guard, z[14]]

    region(mapping, center, n - 3, n - 5)
    return n


def region(mapping, center, beta, gamma):
    # The chart sends some first-variation point to K X^(n-3)+X^(n-5)
    # in the odd block. Here choose an exact dyadic K near the point,
    # and independently verify a real open box for the *complete* chart.
    z0 = [Jet(Box(a), {}) for a in center]
    value = mapping(z0, J0)[0][beta].v.c
    assert UNIT // 2 < abs(value) < 10 * UNIT
    radius = UNIT >> 48
    omega = Jet(Box(0, UNIT >> 126), {})

    def full(x):
        y, _ = mapping(x, omega)
        y[beta] = y[beta] - Jet(Box(value), {})
        y[gamma] = y[gamma] - J1
        return Poly([*y, J1])

    x = [Jet(Box(a, radius), {}) for a in center]
    _, guards = mapping(x, omega)
    assert all(abs(v.v.c) - v.v.r > UNIT // 64 for v in guards)
    vslot = {27: 1, 43: 31, 55: 41}[len(x)]
    U = x[0].v
    V = x[vslot].v
    assert min(abs(z.c) - z.r for z in (U, V)) > UNIT >> 8
    print(
        "Signs of normalized H6, H5, beta*H6:",
        1 if U.c > 0 else -1,
        1 if V.c > 0 else -1,
        1 if value * U.c > 0 else -1,
    )
    print("Signed angular center numerator / 2^224:", value)
    A = Box(value)
    num = A * A * A * A * A * U * U * U
    den = V * V
    key = (len(x), 1 if value * U.c > 0 else -1, 1 if U.c > 0 else -1)
    lo, hi = {
        (27, -1, 1): (-205000, -204000),
        (27, -1, -1): (-1, 0),
        (27, 1, 1): (50, 51),
        (43, 1, 1): (22, 23),
        (55, 1, 1): (27, 28),
    }[key]

    def positive(term):
        return term.c > term.r

    assert (
        positive(den)
        and positive(num - Box(lo * UNIT) * den)
        and positive(Box(hi * UNIT) * den - num)
    )
    print("Scaled octic invariant strictly between", lo, "and", hi)
    verify(full, center, 48, 20, 80, 2)
    assert (UNIT >> 80) + (UNIT >> 50) + (UNIT >> 50) < radius
    print("PASS: |omega| <= 2^-126, all target entries vary by 2^-70")


if __name__ == "__main__":
    seeds = Path(__file__).with_name("odd-flag-seeds.txt").read_text(encoding="ascii")
    assert [run(t) for t in seeds.splitlines()] == [44, 56]
    print("PASS: full ranked systems at the two first variations.")
