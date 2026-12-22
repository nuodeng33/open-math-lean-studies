"""Symbolic checks on the sharp examples in BINARY-MODE, without spectral sampling."""

import sympy as sp

if not __debug__:
    raise RuntimeError("enable assertions")

j = sp.Matrix([[0, -1], [1, 0]])
t, x, y, z, w = sp.symbols("t x y z w", real=True)
a = sp.kronecker_product(j, j)
p = sp.Matrix([x * z, x * w, y * z, y * w])
assert (p.T * a * p)[0].expand() == 0
assert a * a == sp.eye(4) and a.is_symmetric()
e, f, g, h = sp.eye(4).columnspace()
u = (e + h) / sp.sqrt(2)
d = (e - h) / sp.sqrt(2)
v = (f - g) / sp.sqrt(2)
assert a * u == u and a * d == -d and a * v == v
rows = sp.Matrix.hstack(u, (d + t * v) / sp.sqrt(1 + t * t)).T
assert (rows * rows.T).applyfunc(sp.simplify) == sp.eye(2)
trace = (rows * (sp.eye(4) + t * a) * rows.T).trace()
assert sp.simplify(trace - 2 - 2 * t**3 / (1 + t * t)) == 0
print("2 x 2 x 2: product nullity and cubic trace gain 2*t^3/(1+t^2) verified")

# Rational parametrization of the circle in the stability example.
c = (1 - t * t) / (1 + t * t)
s = 2 * t / (1 + t * t)
A = sp.eye(3)[:, :2]
B = c * A * j + s * sp.Matrix([[0, 0], [0, 0], [1, 0]])
assert A.T * B + B.T * A == sp.zeros(2)
assert (sp.eye(2) - B.T * B - sp.diag(0, s * s)).applyfunc(sp.simplify) == sp.zeros(2)
T = A.row_join(B)
U = (T * T.T).extract([1, 2], [1, 2])
assert sp.simplify(4 - (T * T.T).trace() - s * s) == 0
assert sp.simplify(U.det() - s * s) == 0
assert sp.simplify(U.trace() - 2) == 0
assert sp.simplify((T * T.T)[0, 0] - 1 - c * c) == 0
print("3 x 2 x 2: squared deficit, mixed determinant and trace verified")
print(
    "PASS: sharp examples only, global and local classifications use the written proof."
)
