"""Rebuild both R14/R13 systems over Q, including the two actual gate guards.
Adapted from SIX-EXTERIOR-15/algebra.py.
"""

from itertools import product

import verify_arc as arc
from cover import Dual
from flint import fmpq as Q
from flint import fmpq_mpoly_ctx as Ring

if not __debug__:
    raise RuntimeError("Run with assertions.")


def angular(sign, mode):
    q = Q(1, 2)
    R = Ring.get(["G", "J", "U", "V", "b", "L", "t", "A", "B", "C"])
    G, J, U, V, b, L, t, A, _B, C = R.gens()
    ell = sign * t
    scale = ell * b
    coords = [G, J, U, V, b**2, L, t]
    par = [A, C]
    T = {
        12: R.constant(1),
        10: R.constant(-1),
        9: -b,
        8: L,
        7: 2 * b,
        6: U,
        5: b * V,
        4: G,
        3: b * J,
    }

    def square(i):
        return sum(x * T.get(i - k, 0) for k, x in T.items())

    # Exact inverse kappa times the common coefficient rescaling.
    r = -square(15) // b
    Z = {15: sign, 14: A, 13: sign * C / 4}

    def row(i):
        numerator = r * scale ** (24 - i) * Z.get(i, 0)
        denominator = t**9 * b**8
        shifted = numerator // denominator
        assert shifted * denominator == numerator
        return square(i) + shifted

    assert not row(15)
    for i in [14, 13, 12]:
        T[i - 12] = -q * row(i)
        assert not row(i)
    # Rebuild the inverse from the mean X^16 at this scale.
    d, f = T[10], T[9]
    a, w = -d, -f
    mu = -a * d
    g = -a * f - w * d
    assert g == T[7]
    H6 = -w * f - d * mu
    H5 = -a * g - f * mu
    H3 = -g * mu - a * H5 - w * H6
    D, E, F = -2 * a, -2 * w, 6 * a * w
    p = T[6] - H6 - T[8] * D
    v = T[5] - H5 - T[8] * E
    h = T[3] - H3 - T[8] * F
    k = h + 3 * w * p + 3 * a * v
    o = row(8)
    U6, U5, U3 = [row(i) - o * coef for i, coef in zip([6, 5, 3], [D, E, F])]
    full = [row(i) for i in [11, 10, 9, 7]]
    full.extend(
        [
            2 * v * U6 - o * k,
            p * U5 - v * U6,
            p * U3 - h * U6 if mode == "s" else v * U3 - h * U5,
        ]
    )
    got, guards = arc.eqs(coords, par, mode, half=q)
    factors = [b, 1, b, b, b, b, b if mode == "s" else b * b]
    assert full == [x * y for x, y in zip(factors, got)]
    assert [b * b, p, v, r, k, t * r] == [
        guards[0],
        guards[1],
        b * guards[2],
        guards[3],
        b * guards[4],
        guards[7],
    ]
    m = 2 * p * v
    A0, B0, C0 = m * D + k * p, m * E + k * v, m * F + k * h

    def pivot(i, j):
        return m * C0 - A0 * j - B0 * i + 2 * i * j

    assert pivot(m * d - A0, m * f - B0) == b**2 * p * v * guards[5]
    assert pivot(m * a, m * w) == b**2 * p * v * guards[6]
    if sign == 1:
        # Test the exact AD formulas without differentiating Y=b^2.
        z = list(R.gens())[:7]
        zd = [Dual(a, [int(i == k) for k in range(7)]) for i, a in enumerate(z)]
        rows, _ = arc.eqs(zd, par, mode, half=q)
        for row0 in rows:
            assert row0.v == [row0.x.derivative(i) for i in range(7)]


def square_identity():
    R = Ring.get(["M", "S", "U", "K", "T", "Z", "c"])
    M, S, U, K, T, Z, c = R.gens()
    M = S + K * U / 2 - K**2 / 8
    E = Z * c + T * T - S * U + K * (S - U * U) / 4 + K * K * U / 8 - K**3 / 64
    assert K * E == S * S + K * Z * c - M * M + K * T * T
    # D = D_* + k/(2pv)*(0,p,v,h) on the open set.
    R = Ring.get(["x", "y", "z", "a", "b", "p", "v", "h"])
    x, y, z, a, b, p, v, h = R.gens()
    g = z - a * (y - b) - b * (x - a)
    d0, e0, w0 = x - 2 * a, y - 2 * b, z - 2 * a * y - 2 * b * x + 6 * a * b
    k = h - (y - 3 * b) * p - (x - 3 * a) * v
    den = 2 * p * v
    A = den * d0 + k * p
    B = den * e0 + k * v
    assert den**2 * g - den * (A * (y - b) + B * (x - a)) + 2 * A * B == den * (
        den * w0 + k * h
    )


if __name__ == "__main__":
    square_identity()
    for sign, mode in product((1, -1), ("s", "v")):
        angular(sign, mode)
    print("Four systems, actual pivot polynomials and Jacobian identities verified")
