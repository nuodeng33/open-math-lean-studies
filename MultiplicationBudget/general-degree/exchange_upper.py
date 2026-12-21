"""Exact common upper block at degree 44. Requires SymPy and assertions."""

import sympy as s

if not __debug__:
    raise RuntimeError("enable assertions")

X, m, w, j, g, v, a, b, x, y, z, p, q, r, f = s.symbols("X m w j g v a b x y z p q r f")
H = X**8 + X**6 + X**3
L = X**4
T = H * L
R = H + X**2
M = m * R + w * L
N = a * (H + X**2) + b * (L - X)
K = 4 * m * H**2 + 2 * (4 * m - 1) * H * X**2 + x * L * X**2 + y * L * X + z * X**3
g0, f4, f2, f1, f0 = s.symbols("g0 f4 f2 f1 f0")
G = (T + M) * R - K / 4 - 3 * w * T + g * H + p * L + q * X**2 + r * X + g0
F = (
    (T + M) ** 2
    - N**2 / 4
    - 2 * m * G
    + (a * b / 2 - g - 6 * w * m) * T
    + f * H
    + f4 * L
    + f2 * X**2
    + f1 * X
    + f0
)
Y = s.expand(F * G)


def coeff(i):
    return s.expand(Y.coeff(X, i).subs(a**2, 4 * m**2 - s.Rational(9, 4)))


basic = {w: (m + x / 4) / 3}
correction = {x: 2 + 2 * a * b, z: 2 + 2 * a * b, y: -4 + 2 * a * b}
assert [
    coeff(i).subs(basic).subs(correction).expand()
    for i in list(range(42, 28, -1)) + [27]
] == [
    4,
    0,
    6,
    4,
    5,
    12,
    s.Rational(73, 16),
    12,
    s.Rational(47, 4),
    7,
    s.Rational(143, 8),
    s.Rational(33, 4),
    s.Rational(183, 16),
    s.Rational(65, 4),
    s.Rational(61, 4),
]
rows = [28, 26, 25, 24, 23, 22, 21, 19]
fixed = s.Matrix([coeff(i).subs(f4, f4 - g0) for i in rows])
assert g0 not in fixed.free_symbols and f0 not in fixed.free_symbols
A = fixed.jacobian([g, p, q, r, f, f4, f2, f1])
assert A.free_symbols <= {m, w}
assert s.factor(A.det()) == s.Rational(9, 16)
B = s.Matrix([coeff(i).subs(f4, f4 - g0) for i in (20, 18)]).jacobian([g0, f0])
assert B.free_symbols <= {m}
assert s.factor(B.det()) == 1
print("Common coefficients 18..44, pivots 9/16 and 1. PASS")
