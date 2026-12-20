"""Fourth and eighth root coefficient comparison for HIGH-BOUNDARY.md."""

import sympy as sp

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


def square(a):
    return [
        sp.expand(sum(a[j] * a[i - j] for j in range(i + 1))) for i in range(len(a))
    ]


c = [sp.S.One, sp.S.Zero, *sp.symbols("c2:14")]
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

# The next obstruction is the coefficient of X^-1 in Y^(3/8).
wall = {c[j]: 0 for j in (5, 6, 7, 9)}
res = sp.expand(sum(c[j] * f[13 - j] for j in range(14)))
M0 = 2 * f[13] + (x * f[11] + y * f[10]) / 2
tmp = list(s)
for j in range(14):
    tmp[j] = sp.expand(
        tmp[j]
        - (x * tmp[j - 2] / 4 if j >= 2 else 0)
        - (y * tmp[j - 3] / 4 if j >= 3 else 0)
    )
assert not (tmp[13] - M0).subs(wall).expand()
assert not (M0 - 4 * res / 3).subs(wall).expand()
assert (
    not (
        M0 - 4 * (c[13] + 2 * c[2] * c[11] + 2 * c[3] * c[10] + 2 * c[2] * c[3] * c[8])
    )
    .subs(wall)
    .expand()
)
assert not (t[13] - 5 * t[2] * t[11] / 8 - 2 * M0).subs({**wall, c[3]: 0}).expand()
assert res.diff(c[13]) == 3
print("Projected residue, Y^(3/8), and the additional ordinary Y19 condition checked.")

assert not (f[10] - 2 * (c[10] + c[2] * c[8])).subs(wall).expand()
assert not (f[11] - 2 * (c[11] + c[3] * c[8])).subs(wall).expand()
assert (
    not (res - 3 * (c[13] - 2 * c[2] * c[3] * c[8]))
    .subs(wall)
    .subs({c[10]: -c[2] * c[8], c[11]: -c[3] * c[8]})
    .expand()
)
Y22 = t[10] - 3 * t[8] * t[2] / 4 + 91 * t[4] * t[2] ** 3 / 512 - 273 * t[2] ** 5 / 4096
assert not Y22.subs({**wall, c[3]: 0, c[10]: -c[2] * c[8]}).expand()
print("Derivative entries and the seventh ordinary Y22 condition checked.")

# Compare the remaining odd coordinates on the deep intersection.
at_y0 = {**wall, c[3]: 0}
assert not (s[11] - 2 * f[11]).subs(at_y0).expand()
assert not (t[11] - 2 * s[11]).subs(at_y0).expand()
assert not (t[13] - 2 * M0).subs({**at_y0, c[11]: 0}).expand()
assert not (s[9] - b - x * s[7] / 2).subs(c[3], 0).expand()
assert not (s[7] - 2 * Dp).subs(c[3], 0).expand()
assert not (tmp[13] - s[13] + x * s[11] / 4).subs(at_y0).expand()
print("Six ordinary odd vanishings and the boundary derivative at y=0 checked.")
