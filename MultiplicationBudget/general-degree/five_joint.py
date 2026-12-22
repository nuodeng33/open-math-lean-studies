"""Exact arithmetic and the desingularized Jacobian for FIVE-JOINT.md."""

from sympy import Matrix, Poly, expand, symbols
from sympy import Rational as Q

if not __debug__:
    raise RuntimeError("enable assertions")
X, t = symbols("X t")
H = X**8 + X**6 + X**5 + X**3 / 2
L = X**4
T = H * L
R = H + X**2 - X
F = T**2 + (H**2 + H * X**2 - 3 * H * X - L * X**2 + L * X - 2 * X**3) / 4
G = T * R - X**3 / 4


def reduce(f):
    for d0 in (T, H, L, X**2, X, 1):
        f = expand(f - Poly(f, X).nth(Poly(d0, X).degree()) * d0)
    return expand(f)


def q(a, b, c, d, h):
    return (
        a**2,
        2 * a * c,
        2 * a * d,
        2 * b * c - b**2,
        2 * b * d - b**2,
        2 * c * d - h * b**2,
    )


p = t**2 - 1
K = (p, 1 + 2 * p, 1 - 2 * p, 1, -1, t - 2 * p)
basis = (H * H, H * X**2, H * X, L * X**2, L * X, X**3)
assert not reduce(
    (t * R) ** 2
    - 4 * (F + t * G - T**2 - t * T * R)
    - sum(v * u for v, u in zip(basis, K))
)
_, a, b, c, d, e = K
Delta = a - b
N = c - d
W = b * c - a * d
assert expand(p * N**2 - W * Delta) == -4 * p
assert expand((2 * p * e - a * b) * Delta + p * W) == expand(8 * t * p**2 - 2 * p)
print("Pencil and both cubic equations verified.")
s = symbols("s", nonzero=True)
for sign in (1, -1):
    cand = q(s, 1 / s, 1 / (2 * s) + s / 2, 1 / (2 * s) - s / 2, Q(1, 2) - sign * s**2)
    assert all(
        expand(v - z) == 0
        for v, z in zip(cand, (s**2, 1 + s**2, 1 - s**2, 1, -1, sign - s**2 / 2))
    )
print("Two exact moving-prefix escapes verified.")

u, A, C, D = symbols("u A C D")
J = Matrix(
    [
        A**2 * u - K[0],
        A * (1 + C * u) - K[1],
        C - K[3],
        D - K[4],
        u * ((C + D) / 2 + C * D * u / 2 - K[5]),
    ]
).jacobian([t, A, C, D, u])
for sign in (1, -1):
    assert J.subs({t: sign, A: 1, C: 1, D: -1, u: 0}).det() == 2
print("Both regularized escaping inverses have Jacobian 2.")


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


f, g = rev(F, 24, 12), rev(G, 20, 12)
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
