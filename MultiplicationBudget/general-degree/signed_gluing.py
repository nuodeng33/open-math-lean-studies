"""Exact identities in the signed joint comparison, including both rates."""

from sympy import Matrix, Poly, expand, factor, symbols
from sympy import Rational as Q

if not __debug__:
    raise RuntimeError("enable assertions")

r, t, X = symbols("r t X")
s, a, u, v, c, d, h = symbols("s a u v c d h", nonzero=True)
k, b, w = symbols("k b w")
z0, z1 = symbols("z0 z1")
assert (
    expand(w - u * z1 - v * z0 + 2 * z0 * z1 - (u - 2 * z0) * (v - 2 * z1) / 2)
    == w - u * v / 2
)


def q(a, b, c, d, u, v, h):
    return Matrix(
        [
            a * a,
            2 * a * c,
            2 * a * d,
            2 * b * c - u * b * b,
            2 * b * d - v * b * b,
            2 * c * d - h * b * b,
        ]
    )


form = q(k / b, b, (u * b + c / b) / 2, (v * b + d / b) / 2, u, v, h)
desired = Matrix(
    [
        k * k * s,
        k * (u + c * s),
        k * (v + d * s),
        c,
        d,
        (v * c + u * d) / 2 - (h - u * v / 2) / s + c * d * s / 2,
    ]
)
assert (form - desired.subs(s, 1 / b**2)).applyfunc(expand) == Matrix.zeros(6, 1)
print("Square coordinates and independent quartic shifts verified.")

am, ap = symbols("am ap")
H = X**8 + X**6 + X**5 + (Q(1, 2) + am * r * r) * X**3
L = X**4
T = H * L
R = H + X**2 - X
h0 = Q(1, 2) + am * r * r
basis = Matrix([H * H, H * X**2, H * X, L * X**2, L * X, X**3])


def target(pos):
    ci = 1 + Q(pos, 2)
    di = -1 + Q(pos, 2)
    z = am if pos == -1 else ap
    y = Matrix([r, 1 + ci * r, 1 + di * r, ci, di, Q(pos, 2) - (Q(3, 8) + z) * r])
    exact = desired.subs({s: r, k: 1, u: 1, v: 1, c: ci, d: di, h: Q(1, 2) + z * r * r})
    assert (y - exact).applyfunc(expand) == Matrix.zeros(6, 1)
    return y


def qr(t):
    return q(t, 0, t, -t, 1, 1, h0)


m, n = target(-1), target(1)
M = (qr(1) - (m + n) / 2) / 4
N = (m - n) / 8
F = T * T + M.dot(basis)
G = T * R + N.dot(basis)
K = (qr(t) - 4 * (M + t * N)).applyfunc(expand)
assert (
    (K.subs(t, 1) - n).applyfunc(expand)
    == (K.subs(t, -1) - m).applyfunc(expand)
    == Matrix.zeros(6, 1)
)
p = t * t - 1
assert (
    K.subs(r, 0)
    - Matrix([p, 1 + 2 * p, 1 - 2 * p, 1 + t / 2, -1 + t / 2, t / 2 - 2 * p])
).applyfunc(expand) == Matrix.zeros(6, 1)
p0, a, b, c, d, e = K
Delta = a - b
W = b * c - a * d
R1 = expand(p0 * (c - d) ** 2 - W * Delta)
R2 = expand((2 * p0 * e - a * b) * Delta + 2 * h0 * p0 * W)
print("First quintic:", factor(R1))
assert expand(R1 + 4 * p - 8 * t * p**2 - 4 * r * t * p) == 0
assert expand(R2.subs(r, 0) + 2 * p - 2 * t * p * p) == 0
print("Second limiting quintic:", factor(R2.subs(r, 0)))


def rev(f, degree, count):
    return [Poly(f, X).nth(degree - i) for i in range(count)]


def divide(f, g, count):
    b = []
    for i in range(count):
        b.append(f[i] - sum(b[j] * g[i - j] for j in range(i)))
    return b


def sqrt_series(f):
    b = [Q(1)]
    for i in range(1, len(f)):
        b.append((f[i] - sum(b[j] * b[i - j] for j in range(1, i))) / 2)
    return b


f, g = rev(F.subs(r, 0), 24, 12), rev(G.subs(r, 0), 20, 12)
a, b, c, d, i, j = divide(f, g, 12)[6:12]
assert (a, b, c, d, i, j) == (-1, 1, Q(5, 4), 0, -2, -Q(1, 2))
alpha, beta = -d / (2 * b), -d / (2 * a)
q0 = [Q(1), Q(0), alpha, beta] + [Q(0)] * 8
z = sqrt_series(divide(g, q0, 10))
k = z[9]
m = -divide(z, q0, 6)[5] / 2
det = Matrix(
    [
        [a, 1 - alpha, i + alpha * c + beta * b],
        [b, 1 - beta, j + alpha * d + beta * c],
        [m, 0, k],
    ]
).det()
assert (k, m, det) == (0, -Q(1, 4), -Q(3, 8))
print("Pair guards:", (a, b, c, d, i, j), alpha, beta, k, m, det)
