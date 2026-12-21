"""Exact column minor for the last product of history 25."""

from flint import fmpq_mat as Mat
from flint import fmpq_poly as Poly

if not __debug__:
    raise RuntimeError("enable assertions")
x = Poly([0, 1])
q = x**4
s = x * x
L = q
h = x**8 + x**3
t = h * L
m = q + s + x
r = (t + h + x) * m
V = [r, t, h, q, s, x, x**0]


def lin(a):
    return sum(z * f for z, f in zip(a, V[: len(a)], strict=True))


A = (r + lin([0, 1, 2, 3, 4, 5])) * (t + lin([0, 0, 6, 7, 8, 9]))
P = (r + lin([0, 9, 8, 4, 3, 1])) * (t + lin([0, 0, 2, 7, 1, 8]))
B = (P - A) / 4
Ub = [
    t * t,
    r * h,
    r * q,
    r * s,
    r * x,
    t * h,
    t * s,
    t * x,
    h * h,
    h * s,
    h * x,
    x**6,
    x**5,
    x**3,
]
v2 = [*V, *Ub, r * t, r * r]
cols = v2 + [w * z for w in (A, B) for z in V[:-1]]
rows = (
    list(range(7))
    + list(range(8, 19))
    + [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 36, 38, 40, 44]
)
assert B.degree() == 24 and B[24] == 1 and len(rows) == len(cols) == 35
det = Mat([[p[i] for p in cols] for i in rows]).det()
assert det == 900
print("35-row determinant", det)
