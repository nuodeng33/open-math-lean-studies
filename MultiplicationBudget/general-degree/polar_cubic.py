"""Verify the universal equations in POLAR-CUBIC and PARALLEL-REPAIR.
Requires SymPy. No nonlinear solving or approximate arithmetic.
"""

from sympy import Matrix, cancel, discriminant, expand, symbols

if not __debug__:
    raise RuntimeError("enable assertions")

p, u, v, h, x, y, z, A, B, S, D = symbols("p u v h x y z A B S D")
X = x + u * D
Y = y + v * D
E = (
    (z + h * D) * (S**2 - 4 * p * D)
    - S * (X * B + Y * A)
    + 2 * p * X * Y
    + 2 * D * A * B
)
a, d = symbols("a d")
ga = d - p * a
b = (X.subs(D, a * d) - a * A) / ga
c = (Y.subs(D, a * d) - a * B) / ga
M = Matrix([1, a, b, c])
N = Matrix([p, d, A - p * b, B - p * c])


def q(w):
    r, s, t, k = w
    return Matrix(
        [
            r * r,
            2 * r * t,
            2 * r * k,
            2 * s * t - u * s * s,
            2 * s * k - v * s * s,
            2 * t * k - h * s * s,
        ]
    )


def mu(w1, w2):
    return (q(w1 + w2) - q(w1) - q(w2)) / 2


entry = mu(M, N) - Matrix([p, A, B, x, y, z])
assert all(cancel(t) == 0 for t in entry[:5])
assert cancel(entry[5] * ga**2 + E.subs({D: a * d, S: d + p * a})) == 0
disc = discriminant(E, S)
assert expand(disc).coeff(D, 3) == expand(8 * p * h * (2 * h - u * v))
example = disc.subs(
    dict(zip([p, u, v, h, x, y, z, A, B], [1, 1, 1, 1, 2, 3, 4, 2, -1], strict=True))
)
assert expand(example) == 8 * D**3 + 73 * D**2 + 120 * D - 176
assert discriminant(example, D) == 19769600

a0, a1, a2, a3, b0, b1, b2, b3, W0, W1, W2, W3, r, m = symbols("a:4 b:4 W:4 r m")
U = Matrix([a0, a1, a2, a3])
V = Matrix([b0, b1, b2, b3])
W = Matrix([W0, W1, W2, W3])
K = 2 * (mu(U, V) - m * q(W))
C0 = q(U) + r**2 * (q(V) - q(W)) - m * K - m**2 * q(W)
for sign in (-1, 1):
    t = m + sign * r
    assert all(expand(a) == 0 for a in C0 + t * K + t * t * q(W) - q(U + sign * r * V))
fixed = mu(U, V).subs({a0: 1, b1: 1})
det = (
    fixed.jacobian([a1, a2, a3, b0, b2, b3])
    .subs(dict.fromkeys([a1, a2, a3, b0, b2, b3], 0))
    .det()
)
assert expand(det**2 - h**2) == 0
print("Bilinear Jacobian, cubic, discriminant and two-position identities. PASS")

w, l, beta, f, eta, lam, p1, p0, e, i, k = symbols("w l beta f eta lam p1 p0 e i k")
t1, t2 = m + 1 / w, m - 1 / w
s1, s2 = l + w * k, l - w * k


def coord(t):
    return d * t * t + e * t + i


def top(t):
    return t * t + p1 * t + p0


line = cancel((s1 * coord(t1) - s2 * coord(t2)) * w / 2)
assert expand(line - ((2 * m * d + e) * l + (d + w * w * coord(m)) * k)) == 0
test = cancel((top(t1) * s1**2 - top(t2) * s2**2) * w / 2)
assert (
    expand(
        test
        - ((2 * m + p1) * (l * l + w * w * k * k) + 2 * l * k * (1 + w * w * top(m)))
    )
    == 0
)
limit = test.subs({w: 0, l: lam, k: 2 * m * (f - lam) + beta}) - 2 * m * f * f - eta
assert expand(limit + 2 * (lam - f) ** 2 * m - p1 * lam**2 - 2 * lam * beta + eta) == 0
print("Separation equations, scalar limit and midpoint slope. PASS")
