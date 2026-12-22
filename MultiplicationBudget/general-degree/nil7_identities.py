"""Direct product, signed scaling, differential and exponent checks for the degree-44 wall."""

import argparse
from fractions import Fraction as F
from pathlib import Path
from random import Random

from flint import fmpq as Q
from flint import fmpq_poly as P

from nil7_check import KEYS, Poly, Ring, W, equations, read

X = P([0, 1])
rng = Random(742201)


def scalar():
    return Q(rng.choice([-5, -3, -2, -1, 1, 2, 3, 5]), 8)


def free(a):
    return a.degree() <= 4 and a[3] == 0


def direct(x, l, U, disc, rule=None):
    k, h, j, n, i, v, g, L, a, r, s = x[:11]
    H = l**2 + k * U * l + n * U**2 * l + g * U**3
    T = (
        l**3
        + U * (h * l**2 + j * l)
        + U**2 * (i * l**2 + v * l)
        + U**3 * ((g + n * h + k * i - 2 * k * n) * l + L)
    )
    if rule is not None:
        mu, a2, a1, a0 = rule
        assert U**4 == mu * l + a2 * U**2 + a1 * U + a0
        beta = (n - 1) / 2
        alpha = g - k * beta
        gate3 = (l + alpha * U + beta * U**2) * (
            l + (k - alpha) * U + (n - beta) * U**2
        )
        assert free(H - gate3)
        p, q = h - k, i - n
        guard = g - n * p - k * q + 2 * p * q
        B = -n * q * mu
        t1 = j - n * q * a1 - g * q * mu - k * B
        t2 = v - k * p - n * q * a2 - n * B
        t3 = L - g * q * a2 - g * B
        d = (q * t1 + p * t2 - t3) / guard
        f = t1 - (p - k) * d
        m = t2 - (q - n) * d
        gate4 = (H + d * l + f * U + m * U**2) * (l + p * U + q * U**2)
        assert free(T - gate4 - (B - d) * H)

    def gate(coeff, z):
        u, P0, b, y, M, K, M2, K2, f3, f2, f1, f0, fU, fV = coeff
        assert u * u - 4 * P0 == z * z and z
        A = T + (u * H + b * l + M * U + M2 * U**2) / 2
        R = z * (H + y * l + K * U + K2 * U**2) / 2
        return (A + R) * (A - R) + f3 * T + f2 * H + f1 * l + f0 + fU * U + fV * U**2

    l5 = gate(x[11:25], disc[0])
    l6 = gate(x[25:], disc[1])
    G = (l5 - l6) / (x[11] - x[25])
    F0 = l5 - (a + x[11]) * G
    return F0 * G + r * T + s * H


def rescale(x, d):
    L = d**3
    t = d**2
    shared = (
        t / L,
        t / L,
        t / L**2,
        t**2 / L,
        t**2 / L,
        t**2 / L**2,
        Q(1),
        1 / L,
        1 / L,
        1 / L**8,
        1 / L**9,
    )
    pair = (
        1 / L,
        1 / L**2,
        1 / L**2,
        1 / L,
        t / L**3,
        t / L**2,
        t**2 / L**3,
        t**2 / L**2,
        1 / L**3,
        1 / L**4,
        1 / L**5,
        1 / L**6,
        t / L**6,
        t**2 / L**6,
    )
    y = [c * e for c, e in zip(x, shared + pair + pair, strict=True)]
    f = equations(x, {}, raw=True)
    e = equations(y, {}, raw=True)
    for k, q in f.items():
        u, i = k
        assert e[k] == q * L ** (i - 13) * t**u
    return f


def conversion(q, t, U, X0, rule, tau):
    l = t / q**3
    raw = t**11
    scaled = l**11
    for i in range(10):
        for k in range(4):
            a = 4 * tau**3 if (i, k) == (9, 3) else scalar()
            raw += a * t**i * X0**k
            scaled += a * l**i * U**k / (tau**k * q ** (33 - 2 * k - 3 * i))
    assert (
        raw / q**33 == scaled
        and U**4 == rule[0] * l + rule[1] * U**2 + rule[2] * U + rule[3]
    )
    a, b = raw[42] / 11, raw[41] / 11
    assert X0**4 + a * X0**2 + b * X0 + (raw[40] - 55 * a * a) / 11 == t
    assert raw[39] - 110 * a * b == 4 * tau**3
    # The witness lies in each stated linear slice, including the extra row.
    D = (X0 + X0**2) * t**10 + X0**2 * t**9
    for s in (scalar(), -scalar()):
        x = t**11 + s * D
        assert x[39] - Q(10, 11) * x[42] * x[41] == -Q(10, 11) * s * s


def trial(ix, row):
    seed = row[3]
    x = [Q(i, 10**14) for i in seed]
    disc = [scalar(), scalar()]
    for i, d in zip((11, 25), disc):
        x[i + 1] = (x[i] ** 2 - d * d) / 4
    a, b, c = scalar(), scalar(), scalar()
    tau = abs(scalar()) * (-1 if ix % 2 else 1)
    q = abs(scalar())
    t = X**4 + a * X**2 + b * X + c
    U = tau * X / q**2
    l = t / q**3
    rule = (tau**4 / q**5, -a * tau**2 / q**4, -b * tau**3 / q**6, -c * tau**4 / q**8)
    Y = direct(x, l, U, disc, rule) * q**33
    assert Y.degree() == 44 and Y[44] == 1 and Y[43] == 0
    conversion(q, t, U, X, rule, tau)
    # Evaluate in the limiting nilpotent ring at 12 values of l.
    formal = rescale(x, -abs(scalar()))
    for m in range(12):
        z = P([m])
        actual = direct(x, z, X, disc) * (16 * (x[11] - x[25]) ** 2)
        expected = sum(c * X**u * z**i for (u, i), c in formal.items())
        assert not (actual - expected) % (X**4)


def differential(row):
    x = [Ring((W * n) // 10**14) for n in row[3]]
    w = {(s % 4, s // 4): Ring(Poly([a, b])) for s, a, b in row[4]}
    _, J = equations(x, w, True)
    # Keep the parameter fixed and vary one input. The coefficient of
    # the linear monomial is the exact column in the reverse derivative.
    w0 = {key: Ring(a.p[0]) for key, a in w.items()}
    for i in range(39):
        z = x.copy()
        z[i] = Ring(Poly([x[i].p[0], W]))
        y = equations(z, w0)
        assert all(
            a.scaled(9)[1] == b[i].scaled(9)[0] for a, b in zip(y, J, strict=True)
        )
    assert len(KEYS) == 39


def powers():
    # A scale r^b y^(-a) competes with the dominant y^(-a0).
    # Record each as (a,b). Coefficients vanishing at the center cost r.
    def competition(mixed):
        z = [(F(1), F(1)), (F(1, 2), F(1, 2)), (F(1), F(3, 2))]
        z += [(F(1, 31 - 3 * i), F(0)) for i in range(1, 10)]
        z += [(F(2, 29 - 3 * i), F(0)) for i in range(1, 8)]
        z += [(F(1, j), F(0)) for j in range(4, 10)]
        if mixed:
            a0 = F(2, 5)
            z.append((F(1, 3), F(0)))
        else:
            a0 = F(1, 3)
            z.append((F(2, 5), F(3, 5)))
        assert all(a < a0 for a, b in z if not b)
        return min(b / (a - a0) for a, b in z if a > a0)

    assert competition(True) == F(5, 3)
    assert competition(False) == F(3, 2)
    z1 = max(F(1, 31 - 3 * i) for i in range(1, 10))
    z2 = max(F(2, 29 - 3 * i) for i in range(1, 9))
    z3 = max(F(1, j) for j in range(3, 10))
    assert max(z1, z2, z3) == F(2, 5) < F(1, 2)
    # On the C2 stratum M and L2 are comparable, forcing y=O(r^3),
    # and L1=O(L2) bounds the other coordinate by O(r^(3/2)).
    q = F(3, 2) / (1 - F(1, 2))
    assert q == 3 and q - 1 + q / 2 - 1 == F(5, 2)
    assert 1 + F(1, 2) + F(1, 3) == F(11, 6)
    print(
        "relative volume powers",
        q - 1 + q / 2 - 1,
        competition(True) - 1,
        competition(False) - 1,
    )


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ap = argparse.ArgumentParser()
    ap.add_argument("--directory", type=Path, default=Path(__file__).parent)
    data = list(read(ap.parse_args().directory))
    assert len(data) == 114
    for ix, row in enumerate(data):
        trial(ix, row)
    print(
        "114 exact split products, physical changes, signed scalings and nilpotent identities"
    )
    for i in (0, 18, 20, 57):
        differential(data[i])
    print(4 * 39 * 39, "exact Jacobian entries passed")
    powers()
    print("PASS")


if __name__ == "__main__":
    main()
