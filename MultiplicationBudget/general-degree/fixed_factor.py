"""Exact checks for the real two-mark projection with the full factor held fixed."""

from sympy import Matrix, Poly, cancel, expand, symbols

if not __debug__:
    raise RuntimeError("enable assertions")

x, y, p0, p1, h, r = symbols("x y p0 p1 h r")


def column(name):
    return Matrix(symbols(name + "1 " + name + "2"))


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def test(a):
    for term in list(a) if isinstance(a, Matrix) else [a]:
        assert cancel(term) == 0


d = column("d")
e = column("e")
u = column("u")
v = column("v")
z = column("z")
w, t = symbols("w t")
P = 1 + p1 * x + p0 * x**2
B = u + v * x + e * x**2
D = d / h
R = (B[0] * B[1] / P - u[0] * u[1]) / x
L = x * (r * e - (z - D * w) / 2) - D * R
W = R - x * (w + h * r * r * p0) / 2 - h * P * (2 * r * t + x * t * t) / 2
Zpl = x * (
    (2 * (r + x * t) * B - (r + x * t) ** 2 * P * d) / x**2
    - z
    - (2 * r * u - r * r * d) / x**2
)
Z3 = x * (
    (2 * B[0] * B[1] / P - h * (r + x * t) ** 2 * P) / x**2
    - w
    - (2 * u[0] * u[1] - h * r * r) / x**2
)
test((Zpl - D * Z3) / 2 - r * v - B * t - L)
test(Z3 / 2 + h * r * r * p1 / 2 - W)
print("Reciprocal projection and height agree in all three coordinates.")

# Parallel-line limit and the height of the excluded mark.
nu, mu = symbols("nu mu")
dstar = e[0] * e[1] / p0
C = nu * e + mu * u
Zpar = 2 * C + D * (w - 2 * dstar)
wmark = 2 * dstar - h * p0 * nu**2
test(Zpar.subs({mu: 0, w: wmark}) - (2 * nu * e - d * p0 * nu**2))
a2 = Matrix.hstack(e, -u)
test(a2 * Matrix([nu - r, -mu]) - (C - r * e))
test(
    dstar
    - (w + h * r * r * p0) / 2
    - h * p0 * (2 * r * (nu - r) + (nu - r) ** 2) / 2
    - h * r * mu
    - (dstar - w / 2 - h * p0 * nu**2 / 2 - h * r * mu)
)
k = symbols("k")
B0 = u + v * x
Dxy = det(B, B.xreplace({x: y}))
test(Dxy - (y - x) * (det(u, v) + (x + y) * det(u, e) + x * y * det(v, e)))
test(
    det(B, x * (r - nu) * e + k * D).expand().coeff(x, 2)
    - ((r - nu) * det(v, e) + k * det(e, D))
)
print("Both end slopes and the moving parallel-line pole checked.")

# Failure at a prescribed factor. Use independent coefficients for the linear R numerator.
a, b, eps = symbols("a b eps")
N = a + b * x
Py = P.xreplace({x: y})
num = b - a * p1 - a * p0 * (x + y) - b * p0 * x * y
test((N * Py - N.xreplace({x: y}) * P) - (x - y) * num)
d0, d1 = symbols("d0 d1")
A = num * (d0 + d1 * y)
assert Poly(A, x, y).degree_list() == (1, 2)

C = eps**2 * N * P * Py**2 - h * r * eps * A * P**2 * Py - h * x * eps**2 * A**2 * P / 2
diff = Poly(expand(C - C.xreplace({x: y, y: x})), x, y)
assert max(diff.degree_list()) <= 5
quot, rem = diff.div(Poly(x - y, x, y).set_domain(diff.domain))
assert rem.is_zero and max(quot.degree_list()) <= 4
assert expand(quot.as_expr()).subs(eps, 0) == 0
assert expand(quot.as_expr()).diff(eps).subs({eps: 0, r: 0}) == 0
print("Global divided difference:", diff.degree_list(), "to", quot.degree_list())

# The exceptional prefix D=0.
P0 = 1 - x * x
R0 = (1 + x / 2 - P0) / x / P0
test(R0.diff(x) * P0**2 - (1 + x + x**2))
test(det(Matrix([1, 1 + x / 2]), Matrix([1, 1 + y / 2])) - (y - x) / 2)
print(
    "Strict vertical monotonicity and direction determinant in the second failure example."
)
