"""Symbolic identities for NORMAL-EXCLUSION.md. Requires SymPy."""

from sympy import Matrix, Rational, cancel, diff, symbols

a, b, c, d, u, v, p, x, y, z, r, t, s, h = symbols("a b c d u v p x y z r t s h")
L = Matrix(
    [
        [0, 0, -2, -1, 0, 1],
        [-2, 1, 1, 1, Rational(-1, 2), 0],
        [Rational(1, 3), 0, 0, 0, -Rational(1, 2), 0],
    ]
)
J = Matrix([[-Rational(8, 3), 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0]])
K = Matrix([-3, -8, 0, 1, -2, 1])
A = L.col_join(J)
assert A.rank() == 5 and A * K == Matrix.zeros(5, 1)


def q(a, b, c, d):
    return Matrix(
        [a * a, 2 * a * c, 2 * a * d, 2 * b * c - b * b, 2 * b * d, 2 * c * d - b * b]
    )


def check(w):
    assert all(cancel(f) == 0 for f in w), w


Z = q(a, b, a + u, -b + v)
D = L * Z
check(
    D
    - Matrix(
        [
            -2 * a * v - 4 * b * u + 2 * u * v,
            2 * (a + b) * u + (2 * a - b) * v,
            a * a / 3 + b * b - b * v,
        ]
    )
)
check(J * Z.subs({u: 0, v: 0}) - Matrix([-2 * a * a / 3, -2 * a * b]))
det = D[:2, :].jacobian([u, v]).det()
check([det.subs({u: 0, v: 0}) - 4 * (a * a - a * b + b * b)])
# Use different symbols to distinguish the ratio t=b/a from the shift v.
sol = {
    u: (a * a - a * b + b * b) / (a + b),
    v: -2 * (a * a - a * b + b * b) / (2 * a - b),
}
check([det.subs(sol) + 4 * (a * a - a * b + b * b)])
Z1 = Z.subs(sol).subs(b, t * a)
P = 3 * t**3 + 5 * t + 2
check(L * Z1 - Matrix([0, 0, a * a * P / (3 * (2 - t))]))
check(
    J * Z1
    - Matrix(
        [
            2 * a * a * (3 * t * t - 4 * t + 2) / (3 * (1 + t)),
            -2 * a * a * (2 + t * t) / (2 - t),
        ]
    )
)
check([diff(-6 * (t * t + 2) / P, t) - 6 * (3 * t**4 + 13 * t * t - 4 * t + 10) / P**2])
# In the two charts at infinity h is the reciprocal square.
Zc = Matrix(
    [
        u * u * h,
        2 * u,
        2 * u * d * h,
        2 * v - v * v * h,
        2 * v * d * h,
        2 * d - v * v * h,
    ]
)
Zd = Matrix(
    [
        u * u * h,
        2 * u * d * h,
        2 * u,
        2 * v * d * h - v * v * h,
        2 * v,
        2 * d - v * v * h,
    ]
)
check(Zc.subs(h, t**2) - q(u * t, v * t, 1 / t, d * t))
check(Zd.subs(h, t**2) - q(u * t, v * t, d * t, 1 / t))
for chart, solu, point, level in [
    (Zc, {h: 0, u: r / 2, v: -r / 2, d: -r / 2}, Matrix([0, r, 0, -r, 0, -r]), 0),
    (Zd, {h: 0, u: -s / 2, v: -s, d: -s}, Matrix([0, 0, -s, 0, -2 * s, -2 * s]), s),
]:
    check(chart.subs(solu) - point)
    check(L * point - Matrix([0, 0, level]))
    tangent = chart.jacobian([u, v, d, h]).subs(solu)
    assert tangent.row_join(K).rank() == 5
    assert (A * tangent).rank() == 4
assert (L * Zc.subs(h, 0)).jacobian([u, v, d]).rank() == 2
assert (L * Zd.subs(h, 0)).jacobian([u, v, d]).rank() == 3
print(
    "Normal cone, finite branches, projected derivatives and two infinity charts. PASS"
)
