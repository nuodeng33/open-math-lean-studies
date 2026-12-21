"""Exact sample for THREE-35.md. Requires SymPy."""

import sympy as s

if not __debug__:
    raise RuntimeError("enable assertions")

X, t = s.symbols("X t")
S = X**8
L = X**4 + X**2 + X
H = S + (X**4 + X**2 - X) / 2
R = X**6
T = S * L + R
W = S + X**4
A = T**2 - W**2
Q, D, E = T + 2 * S + X**4, T + S + X**2, 2 * T + X
c = e = s.S.One
assert s.expand(T - H * L + (S + X**4 - X**2) / 2) == 0

V = [1, X, X**2, X**4, S, T]
B = V + [S * z for z in V[1:]]
H0 = B + [A, S * A]
section = [
    2 * S**2 * T,
    2 * S * T * X**4,
    2 * S * T * X**2,
    2 * S * T * X,
    S**3,
    2 * S**2 * X**2,
    2 * S**2 * X,
    S * X**6,
    S * X**5,
    S * X**3,
    X**7,
    X**5,
    X**3,
]


def block(items):
    return s.Matrix([[s.Poly(z, X).nth(i) for i in range(33)] for z in items]).T


matrix = block(H0 + section)
assert matrix.rank() == 26
res = -S * D**2 - 2 * D * E + (c * S + e) * (Q**2 - E**2)
dirs = [-2 * (S * D + E) * v for v in V[1:]]
dirs += [-2 * (D + (c * S + e) * E) * v for v in V[1:]]
dirs += [2 * (c * S + e) * Q * S, S * (Q**2 - E**2), Q**2 - E**2]
assert block(H0 + dirs).rank() == 26
cols = list(matrix.gauss_jordan_solve(block([res]))[0])[13:]
u, U, a0, F, C, G7, G = (
    cols[0],
    s.Matrix(cols[1:4]),
    cols[4],
    s.Matrix([0, *cols[5:7]]),
    s.Matrix(cols[7:10]),
    cols[10],
    s.Matrix(cols[11:]),
)
v = w = s.Matrix([1, 0, 0])
rho = s.Matrix([1, 0, 0])
L0 = s.Matrix([1, 1, 1])


def mult(x):
    i, j, k = x
    return s.Matrix([[j, i, 0], [k, 0, i], [0, k, j]])


def prod(x, y):
    return mult(x) * y


# The three choices, in the order of the proof.
j, r, z = -4, s.Rational(1, 5), 2
Z = U - j * v
M0 = u * v + j * w + r * Z - F + z * L0
assert M0 == s.Matrix([0, s.Rational(4, 5), -s.Rational(2, 5)])
b0 = s.Symbol("b")
Y = (
    mult(L0).inv()
    * (
        C
        - 2 * prod(v, U)
        - j * (prod(w, w) - prod(v, v))
        + t * prod(Z, Z)
        + b0 * prod(M0, M0)
        - 2 * z * rho
    )
    / 2
)
b = s.solve(2 * Y[2] - G7, b0)[0]
Y = Y.subs(b0, b)
alpha, ell, h = s.Matrix.hstack(v, Z, -M0).inv() * Y
p = 1 + j * t
n = alpha - j * ell
assert s.expand(b + 25 * (3 * t - 1) / 8) == 0
f2 = s.expand(b * (p * (j - a0) + 2 * u * r - j * r**2 + t * u**2) - p)
f3 = s.expand(b * (1 + ell * n) - p * h**2)
rem = s.rem(f3, f2, t)
assert s.expand(f2 + 3 * (5 * t - 1) * (65 * t - 23) / 8) == 0
assert s.expand(f3 - (5 * t - 1) * (25 * t**2 + 175 * t - 61) / 8) == 0
assert s.expand(rem - 685 * (5 * t - 1) / 1352) == 0

# Check the last two projected rows against the direct expansion as well.
P = 2 * prod(v, Y) + alpha * (prod(w, w) - prod(v, v))
P += t * (-ell * prod(Z, Z) + 2 * h * prod(Z, M0) - n * b / p * prod(M0, M0))
Yp = (s.Matrix([X**4, X**2, X]).T * Y)[0]
J = s.Poly(s.rem(R * Yp, S, X), X)
P += 2 * s.Matrix([J.nth(i) for i in [6, 5, 3]])
root = s.Rational(1, 5)
assert s.Matrix(P[1:]).subs(t, root) == G
assert (1 / (p * h**2 / b)).subs(t, root) == 25
assert ((n + p / t * ell) ** 2 + 4 * p / t).subs(t, root) == 5
assert ((n * (n + p / t * ell) + 2 * p / t) / t).subs(t, root) == 7
print("Basis and derivative ranks 26. Three choices reproduce the true sample.")
print("Quadratic", s.factor(f2))
print("Cubic", s.factor(f3))
print("Remainder", s.factor(rem))
print("Last two rows and real guards verified.")
