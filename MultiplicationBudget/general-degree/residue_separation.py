"""Test the direct mixed derivatives in RESIDUE-SEPARATION.

Run with the existing residue_five.py on the import path.
The parent module first runs its own rational checks.
"""

from sympy import cancel, symbols

import residue_five as m

if not __debug__:
    raise RuntimeError("enable assertions")


def at(series, weight):
    return series.get(weight, m.R.zero)


def direct(target, offset, index, order):
    position = offset + 4 + index
    return at(m.coeff(m.J, target, position), position - 4 * order).diff(m.b)


def low(target, offset, order):
    return tuple(direct(target, offset, i, order) for i in (2, 3))


def high(target, offset, order):
    return tuple(
        direct(target, offset, i, order) + d * direct(target, offset, 4, order)
        for i, d in ((6, m.d), (7, m.e))
    )


assert low(m.Sn, 8, 1) == (0, 0)
assert high(m.Sn, 8, 2) == (0, 0)
assert high(m.top({0: 1}), 0, 0) == (-2 * m.U, -2 * m.V)
assert low(m.neg, 20, 4) == (0, 0)
assert high(m.neg, 20, 5) == (0, 0)


def cv(i):
    return at(m.C[20 - i], 16 - i).diff(m.b)


assert cv(12) == 0
assert cv(6) == cv(8) * m.u
assert cv(5) == cv(8) * m.v
print("All 10 direct derivative coefficients and both low entries verified")

# The direct b_L correction to the two divided square rows.
r, s, a, c, bL, e, i, k, u1, u2 = symbols("r s a c bL e i k u1 u2")


def square(v, w):
    return 2 * v * w - v**2 * k


left = square(2 * c - a - e * bL, i + e * u1)
right = square(a + e * bL + e * r * (a - c) * s, i + e * u2)
equation = left - right + 4 * e * bL * (i - a * k)
assert cancel(equation.diff(e, bL).subs(e, 0) / (4 * (c - a)) - k) == 0

# Two scalar projections solve for the mixed derivatives.
x, x3, y, z, lk, G = symbols("x x3 y z lk G")
twodz = x - y * lk + lk
M = -x3 * (twodz + z * lk - x)
W = -2 * x3 * lk * G + 2 * x3 * lk
assert cancel(M / (x3 * lk) - (y - z - 1)) == 0
assert cancel(W / (2 * x3 * lk) - (1 - G)) == 0
print("Divided square correction and two analytic pivots verified")
