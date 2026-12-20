"""Fourth and eighth root coefficient comparison for HIGH-BOUNDARY.md."""

import sympy as sp

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


def square(a):
    return [
        sp.expand(sum(a[j] * a[i - j] for j in range(i + 1))) for i in range(len(a))
    ]


c = [sp.S.One, sp.S.Zero, *sp.symbols("c2:10")]
f = square(c)
s = square(f)
t = square(s)
x, y, z = s[2], s[3], s[5]
assert sp.expand(x * y - 4 * z / 3 + 16 * c[5] / 3) == 0
Dq = s[6] / 2 - 3 * s[4] * x / 8 - 3 * y**2 / 16 + 7 * x**3 / 64
Dp = s[7] / 2 - 3 * s[4] * y / 8 + 3 * y * x**2 / 64
b = s[9] - s[6] * y / 2 + 3 * s[4] * x * y / 8 + y**3 / 8 - y * x**3 / 32 - x * s[7] / 2
assert sp.expand(Dq - 2 * c[6]) == 0
for expr in [Dp - 2 * c[7], b - 2 * f[9], b - 4 * (c[9] + c[2] * c[7] + c[3] * c[6])]:
    assert sp.expand(expr.subs(c[5], 0)) == 0
assert (
    sp.expand(
        (Dq - t[6] / 4 + 7 * t[2] * t[4] / 32 - 35 * t[2] ** 3 / 512).subs(c[3], 0)
    )
    == 0
)
for i in (3, 5, 7, 9):
    assert t[i].subs({c[j]: 0 for j in range(3, i, 2)}) == 8 * c[i]
assert s[7].subs({c[3]: 0, c[5]: 0}) == 4 * c[7]
print("Eighth-root pivots, two axes and all four ordinary odd coordinates checked.")
