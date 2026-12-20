"""Additional identities for TEN-TRANSITION.md. Run python -B ten_transition.py."""

import sympy as sp
from tilted_ten import K, S, b, v

if not __debug__:
    raise RuntimeError("Enable assertions.")


def turned():
    # x-vectors here are the reciprocal-polynomial coefficients.
    y = S[3]
    for j in (11, 12, 13, 15):
        assert K[j].derivative(18 + 15 - 8) == (
            v * (y + b) / 4 if j == 15 else -v / 2 if j == 12 else 0
        )
        assert K[j].derivative(18 + 15 - 5) == (-v / 2 if j == 15 else 0)
    assert (K[5] - y * K[2]).derivative(4 + 5 - 2) == S[0] / 2
    print("Four exact shape shifts and the J pivot OK")


def slopes():
    m, n, s, y, B, v0 = sp.symbols("m n s y B v")
    d = 1 / v0
    W = m - d * n
    b0 = (y - B) / 4
    w = 2 * W * v0 / s
    h = d * s * w * w
    E = W - 2 * d * s * w
    z8 = h + 2 * d * n * w + E * w
    z5 = h * (y - 2 * b0) + 2 * d * n * w * (y - 3 * b0) + E * w * (y - 3 * b0)
    assert sp.cancel(2 * (y - 3 * b0) * d * s * w + y * d * n + E * B - y * m) == 0
    dG = v0 * z8 / 2
    dI = v0 * (z5 - (y + B) * z8 / 2) / 2
    assert sp.cancel(dG + (m * v0 - n) * (m * v0 - 3 * n) / s) == 0
    assert sp.cancel(dI - b0 * (m * v0 - n) * (3 * m * v0 - 5 * n) / s) == 0
    print("S2 and R6 simultaneous transition OK")


def cubic():
    u, z, j, C, l, h, t, d = sp.symbols("u Z J C l h t d")
    A, W = sp.symbols("A W")
    f = sp.Matrix([h + (A + j) * W, 2 * h + A * W, (2 * j - 3 * A) * h - 2 * A**2 * W])
    den = 2 * j * z + 3 * j * u - C
    g = C * (z - u) + 2 * j * u * u - den * h
    assert sp.expand(g.subs({u: f[1], z: f[0], C: f[2]}, simultaneous=True)) == 0
    s = sp.Symbol("s")
    tau = t * (u - d * l)
    xi = z - 2 * d * t * l
    res = g.subs({u: tau, z: xi, h: d * s * t**2}, simultaneous=True)
    assert (
        sp.expand(
            res
            - C * z
            + C * (u + d * l) * t
            - (2 * j * (u - d * l) ** 2 - d * s * (2 * j * z - C)) * t**2
            + j * d * s * (3 * u - 7 * d * l) * t**3
        )
        == 0
    )
    assert (
        sp.cancel(f.jacobian([h, W, A]).det() - (2 * j * f[0] + 3 * j * f[1] - f[2]))
        == 0
    )
    assert sp.discriminant(res, t) != 0
    for denom in [tau + xi, 2 * j * xi + 3 * j * tau - C]:
        assert sp.resultant(res, denom, t).expand() != 0
    for bad in (A, A + j, A + 2 * j, 2 * A + j, A - j):
        lead = sp.cancel(bad.subs(A, (j * tau - C) / (xi + tau)))
        assert sp.resultant(res, lead.as_numer_denom()[0], t).expand() != 0
    # At fixed shape the raw coefficient E for S2 vanishes at b=0 after projection.
    u5, gg, x, y = sp.symbols("u5 gamma x y")
    assert sp.expand(2 * (u5 - x * y) - 2 * y * (gg - x) - 2 * (u5 - y * gg)) == 0
    print("Fixed-slope cubic, denominator, Jacobian and projected S2 response OK")


if __name__ == "__main__":
    turned()
    slopes()
    cubic()
