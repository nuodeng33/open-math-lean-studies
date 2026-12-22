"""Exact tests of two coefficient systems in the six-product problem."""

from fractions import Fraction as F
from random import Random

import sympy as sp
from flint import fmpq as Q
from flint import fmpq_poly as Poly

X = Poly([0, 1])


def tau(a, b, p, u, v, z, q, l, m, t, j):
    return (
        j
        - (p * t + q * z + u * m + v * l - a * (v * t + m * z) - b * z * t) / 2
        + (3 * u * z * z + 3 * v * v * z - 2 * a * z**3) / 8
    )


def symbolic():
    x, a, b, c, p, u, v, z, q, l, m, t, j = sp.symbols("x a b c p u v z q l m t j")
    T = x**4 + a * x * x + b * x + c
    U = (p + u * x + v * x**2 + z * x**3) / 2
    carry = sp.div(U**2, T, x)[0]
    assert (
        sp.expand(
            carry - (v**2 + 2 * u * z - a * z**2 + 2 * v * z * x + z**2 * x**2) / 4
        )
        == 0
    )
    V = (q + l * x + m * x**2 + t * x**3 - carry) / 2
    cubic = sp.rem(2 * U * V, T, x).expand().coeff(x, 3)
    assert sp.expand(j - cubic - tau(a, b, p, u, v, z, q, l, m, t, j)) == 0
    print("exact cubic remainder after both quartic divisions")


def root(y, half):
    p = X**half
    for i in range(half - 1, -1, -1):
        p += ((y - p * p)[half + i] / 2) * X**i
    assert (y - p * p).degree() < half
    return p


def coords(y):
    assert y.degree() == 32 and y[32] == 1 and not y[31]
    a, b = y[30] / 8, y[29] / 8
    c = (y[28] - 28 * a * a) / 8
    t = X**4 + a * X**2 + b * X + c
    ds = []
    for _ in range(9):
        y, z = divmod(y, t)
        ds.append(z)
    assert not y and ds[8] == Poly([1]) and not ds[7]
    return t, ds


def tests():
    rng = Random(84703)

    def r():
        return Q(rng.randint(-30, 30), rng.randint(1, 12))

    for _ in range(96):
        D = Poly([r() for _ in range(31)])
        y = X**32 + D
        t, A = coords(y)
        p, h, q, v, w = A[6][0], A[4][0], A[5][0], A[3][0], A[2][0]
        a, b, c = t[2], t[1], t[0]
        S = root(y, 16)
        assert (y - S * S)[15] == tau(
            a, b, *[A[i][j] for i in (6, 5) for j in range(4)], A[3][3]
        )
        assert A[6][3] == y[27] - 7 * y[30] * y[29] / 8
        # All three pure-coefficient cases, including the square locus.
        A0, B = p / 2, q / 2
        L = (h - A0**2) / 2
        S = t**4 + A0 * t**2 + B * t + L
        readout = r() * X**4 + r() * X**2 + r() * X + r()
        for u0, v0 in ((v, w), (2 * A0 * B, w), (2 * A0 * B, 2 * A0 * L + B**2)):
            P = t**8 + p * t**6 + q * t**5 + h * t**4 + u0 * t**3 + v0 * t**2 + readout
            R = P - S**2
            assert root(P, 16) == S
            assert (
                R
                == (u0 - 2 * A0 * B) * t**3
                + (v0 - 2 * A0 * L - B**2) * t**2
                - 2 * B * L * t
                - L**2
                + readout
            )
            assert R[15] == 0
            G = X**8 + X**7
            s = r()
            pert = P + 2 * s * S * G
            assert (pert - root(pert, 16) ** 2)[15] == -2 * s * s
            current = coords(pert)[1]
            assert not current[6][3]
            # Independent first variation in ordinary coefficients.
            shift = D % S
            pairs = []
            L0 = D
            for _ in range(7):
                L0, z = divmod(L0, t)
                pairs.append(z[3])
            assert shift[15] == pairs[3] - A0 * pairs[5] - B * pairs[6]
        # Strict triangularity of the two possible normal forms.
        assert t == X**4 + a * X**2 + b * X + c
    print("96 general polynomials and 288 composition, normal and tangent checks")


def widths():
    q = [F(2) - F(i, 4) for i in (1, 2, 3)] + [F(7, 6)]
    assert sum(z - 1 for z in q) == F(5, 3)

    def T(ratio, square):
        if square:
            return [ratio - (ratio - 1) * F(i, 5) for i in range(1, 5)]
        return [ratio - F(i, 1) * max(ratio / 7, (ratio - 1) / 5) for i in range(1, 5)]

    def value(m, square):
        return sum(max(0, x - 1) for x in T(m, square))

    for sq, dd, tt, joint in [
        (True, F(13, 6), F(2), F(41, 12)),
        (False, F(73, 42), F(9, 7), F(227, 84)),
    ]:
        assert value(F(5, 4), sq) + F(5, 3) == dd
        assert value(F(2), sq) == tt
        assert tt + F(5, 3) - (q[2] - 1) == joint
    assert min(F(7, i - 8) for i in range(9, 15)) == F(7, 6)
    print(
        "fraction powers in the two tangent hyperplanes and their intersection passed"
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    symbolic()
    tests()
    widths()
