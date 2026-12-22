"""Exact signed horizontal-axis exchange checks. Uses only python-flint."""

from random import Random

from flint import fmpq as Q
from flint import fmpq_poly as P

rng = Random(47077)
X = P([0, 1])


def random_q():
    return Q(rng.choice((-7, -5, -3, -1, 1, 3, 5, 7)), rng.randint(2, 8))


def free(p):
    return p.degree() <= 4 and p[3] == 0


def read(p, t, q, f, b):
    # t=q^3 Z. Divide in the ordinary unscaled polynomial ring.
    slots = []
    for i in range(12):
        p, r = divmod(p, t)
        slots.extend(
            [
                q ** (3 * i) * r[j] / d
                for j, d in ((0, 1), (2, f), (1, -b * f * f), (3, -b * f**3))
            ]
        )
    assert not p
    return slots


def test(ix):
    a, b, c = random_q(), random_q(), random_q()
    q = abs(random_q())
    N = q**3
    f = random_q()
    tau = f * q * q
    t = X**4 + a * X**2 + b * X + c
    Z = t / N
    U = f * X**2
    V = -b * f * f * X
    W = U * V
    mu, al, ch, nu = f * f * N, -a * f, -c * f * f, b * b * f**3
    assert U**2 == V + mu * Z + al * U + ch and V**2 == nu * U
    assert W * U == V**2 + mu * Z * V + al * W + ch * V
    assert W * V == nu * U**2 and W * W == nu * (W + mu * Z * U + al * U**2 + ch * U)
    delta = -4 * b * tau**3
    p = 2 + ix % 2
    Aj = (1 if ix % 3 else -1) * abs(b) * f * f * N**p
    assert N ** (3 * p - 4) == 16 * abs(Aj) ** 3 / (abs(b) * delta**2)
    z = (t**11 + X**3 * delta * t**9 + Aj * X * t ** (11 - p)) / N**11
    target = read(z, t, q, f, b)
    assert target[44] == 1 and target[39] == 4
    assert target[4 * (11 - p) + 2] == (-1 if Aj * b > 0 else 1)
    # The 39-row chart.
    k, h, j, n, i, v, g, ell = [random_q() for _ in range(8)]
    H = Z**2 + k * U * Z + n * V * Z + g * W
    T = (
        Z**3
        + U * (h * Z**2 + j * Z)
        + V * (i * Z**2 + v * Z)
        + W * ((g + n * h + k * i - 2 * k * n) * Z + ell)
    )
    de = (n - 1) / 2
    al0 = g - k * de
    gate3 = (Z + al0 * U + de * V) * (Z + (k - al0) * U + (n - de) * V)
    assert free(gate3 - H)
    p0, q0 = h - k, i - n
    J = Z + p0 * U + q0 * V
    C = read(T - H * J, t, q, f, b)
    D = read(T - H * J - C[8] * H, t, q, f, b)
    m = g - n * p0 - k * q0 + 2 * p0 * q0
    z0 = (q0 * D[5] + p0 * D[6] - D[3]) / m
    gate4 = (H + z0 * Z + (D[5] - (p0 - k) * z0) * U + (D[6] - (q0 - n) * z0) * V) * J
    assert free(gate4 + (C[8] - z0) * H - T)

    def product(u):
        d = random_q()
        A = 2 * T + u * H + random_q() * Z + random_q() * U + random_q() * V
        B = H + random_q() * Z + random_q() * U + random_q() * V
        return (A + d * B) * (A - d * B) / 4 + sum(
            random_q() * w for w in (T, H, Z, U, V, 1)
        )

    l, r = product(1), product(-1)
    Z0 = (l - r) / 2
    Y = (l - (random_q() + 1) * Z0) * Z0 + random_q() * T + random_q() * H
    assert read(Y, t, q, f, b)[43:] == [0, 1, 0, 0, 0]
    # The 36-row chart with the three upper rows as separate inputs.
    d2, d3, d5 = [random_q() for _ in range(3)] if ix % 2 else [Q(0), Q(0), Q(4)]
    h, v, b1, j1, k0 = [random_q() for _ in range(5)]
    d, e = (d2 - 4 * h) / 3, (d3 - 4 * v) / 3
    w = h * v + (d5 + 3 * d * e - d2 * d3) / 4
    H = Z**2 + h * Z * V + v * Z * U + w * W
    L = Z + d * V + e * U
    T = (
        Z**3
        + (h + d) * Z**2 * V
        + (v + e) * Z**2 * U
        + (w + h * e + v * d) * Z * W
        + b1 * Z * V
        + j1 * Z * U
        + k0 * W
    )
    alpha, beta = (h + 1) / 2, (h - 1) / 2
    gate3 = (Z + alpha * V + (alpha * v - w) * U) * (Z + beta * V + (w - beta * v) * U)
    assert free(gate3 - H)
    g = w - h * e - v * d + 2 * d * e
    if not ix % 2:
        assert g == 1 + 77 * h * v / 9
    B = -v * e * mu
    bp = b1 - v * e - w * e * mu - B * h
    jp = j1 - h * d * nu - v * e * al - B * v
    kp = k0 - w * e * al - B * w
    z0 = (e * bp + d * jp - kp) / g
    gate4 = (H + z0 * Z + (bp + (h - d) * z0) * V + (jp + (v - e) * z0) * U) * L
    assert free(gate4 - (z0 - B) * H - T)

    def linear(*terms):
        return sum(random_q() * c0 for c0 in terms)

    M = T + linear(H, Z, V, U)
    R = H + linear(Z, V, U)
    G0 = linear(H, Z, V, U)
    K = linear(H, Z, V, U)
    rr = random_q()
    plus = (M + G0 + rr * (R + K)) * (M - G0 + rr * (R - K))
    minus = (M + G0 - rr * (R + K)) * (M - G0 - rr * (R - K))
    D = (plus - minus) / (4 * rr)
    out = ((plus + minus) / 2 + random_q() * D + linear(T, H, Z, V, U, 1)) * (
        D + linear(T, H, Z, V, U, 1)
    ) + linear(T, H)
    actual = read(out, t, q, f, b)
    assert [actual[j] for j in (44, 43, 42, 41, 39)] == [1, 0, d2, d3, d5]
    assert (out * N**11)[42] == 11 * a + d3 * f * N
    assert (out * N**11)[41] == 11 * b - d2 * b * f * f * N


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for ix in range(160):
        test(ix)
    print("160 independent conversions, both charts and both top-slot orders passed")
