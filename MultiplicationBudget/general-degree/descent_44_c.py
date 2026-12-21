"""Independent expansion of the common C head and the two escape tests.

Only the cubic anchor is reused. Requires SymPy and dyadic_chart.
"""

from sympy import Matrix, expand, symbols

from six_cubic import SEED, UNIT, chart, refine, verify

if not __debug__:
    raise RuntimeError("enable assertions")

a, b, c, d, e, m, r, i, j = symbols("a b c d e m r i j")
s, t, k = a + d, b + e, c + a * e + b * d
R = {8: 1, 6: a, 5: b, 3: c}
M = {12: 1, 10: s, 9: t, 8: m, 7: k, 6: r, 5: i, 3: j}


def mul(P, Q):
    out = {}
    for u, w in P.items():
        for v, z in Q.items():
            out[u + v] = out.get(u + v, 0) + w * z
    return out


def scale(X, n):
    return mul(X, {n: 1})


def L(Q):
    return (
        Q.get(7, 0)
        - b * Q.get(10, 0)
        - a * Q.get(9, 0)
        + (2 * a * b - c) * Q.get(12, 0)
    )


def chi(Q):
    return (
        Q.get(11, 0)
        - (k - 2 * s * t) * Q.get(16, 0)
        - t * Q.get(14, 0)
        - s * Q.get(13, 0)
    )


for deg in [0, 1, 2, 4]:
    assert expand(L(scale(R, deg))) == 0
    assert expand(chi(scale(R, deg))) == 0
    assert expand(chi(scale(M, deg))) == 0
h = c - a * e - b * d + 2 * d * e
assert expand(chi(mul(R, R)) - h) == 0
assert expand(L(mul(R, R)) - (2 * a**3 * b - 3 * a * a * c - b**3)) == 0
A, B, p, q, y = symbols("A B p q J")
C = 4 * ((y - (3 * s - p) * (3 * t - q)) / 3) + (4 * s - A) * (4 * t - B)
vec = Matrix([1, A, B, A * B - C])
cols = Matrix([1, s, t, s * t])
mat = Matrix(
    [[4 * (y - p * q) / 3, 4 * q, 4 * p, 4], [0, 0, -4, 0], [0, -4, 0, 0], [1, 0, 0, 0]]
)
assert expand((vec.T * mat * cols)[0]) == 0 and mat.det() != 0
assert (
    expand(
        4 * (k - s * t)
        + (4 * s - (a + 3 * s)) * (4 * t - (b + 3 * t))
        - 4 * (c - a * b)
        + 3 * d * e
    )
    == 0
)
print("C product-space functional and invertible projective test. PASS")
center = refine(chart, [v * UNIT // 10**17 for v in SEED], 3)
verify(chart, center, 23, 7, 150, 2)
assert min(abs(center[v]) for v in (2, 3)) > UNIT >> 23
print("H6, H5 on C at the cubic. Numerators at scale 2^224", *center[2:4])
print("PASS")
