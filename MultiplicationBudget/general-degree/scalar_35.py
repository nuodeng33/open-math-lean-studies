"""Rational pencil and involution for SCALAR-35.md. Requires SymPy."""

import sympy as s

if not __debug__:
    raise RuntimeError("enable assertions")

X, t = s.symbols("X t")
S = X**8
L = X**4 + X**2 + X
H = S + (X**4 + X**2 - X) / 2
T = S * L + X**6
A = T**2 - (S + X**4) ** 2
Q, D, E = T + 2 * S + X**4, T + S + X**2, 2 * T + X
# c=e=1, d=1, f=2.
R = -S * D**2 - 2 * D * E + (S + 1) * (Q**2 - E**2)
assert s.expand(T - H * L + (S + X**4 - X**2) / 2) == 0

basis = [X, X**2, X**4, S, T]
old = [1, *basis, *[S * v for v in basis], A, S * A]
cols = [-2 * (S * D + E) * v for v in basis]
cols += [-2 * (D + (S + 1) * E) * v for v in basis]
cols += [2 * (S + 1) * Q * S, S * (Q**2 - E**2), Q**2 - E**2]


def block(items):
    return s.Matrix([[s.Poly(z, X).nth(i) for i in range(33)] for z in items]).T


J = block(old + cols)
assert J.rank() == 26
W = [1, *basis]
square = [v * w for i, v in enumerate(W) for w in W[i:]]
assert block(square + [S * v for v in square]).rank() == 26

# The derivative annihilates old rows. On the last 13 columns it gives dj.
dj = s.Matrix([0] * 13 + [0] * 4 + [-2] + [0] * 4 + [-4] + [0, -3, 0])
indices = J.T.rref()[1]
dual = J[list(indices), :].T.inv() * dj


def deriv(p):
    return (dual.T * block([p])[list(indices), :])[0]


M = s.Matrix([[deriv(S * v * w) for w in basis] for v in basis])
M[4, 4] -= 1
B = s.Matrix([[deriv(v * w) for w in basis] for v in basis])
assert M[3, 3] == -s.Rational(8, 19)
q = s.Matrix([0, 0, 1, 2, 1])
d = s.Matrix([0, 1, 0, 1, 1])
f = s.Matrix([1, 0, 0, 0, 2])
assert M * d + B * f == B * d + (M + B) * f == s.zeros(5, 1)
assert (M * q)[3] == 0
U, V, k = (q.T * M * q)[0], (q.T * B * q)[0], deriv(R) + 4
assert (19 * U, 19 * V, 19 * k) == (84, -54, 30)
assert V**2 - k * U != 0
chi = s.expand((M + t * B).det())
true = t**2 - t - 1
assert s.expand(19808792 * chi + 45 * true * (87120 * t**2 + 328791 * t - 213793)) == 0
assert s.gcd(chi, s.diff(chi, t)) == s.gcd(chi, k * t + V) == s.gcd(chi, t) == 1
inv = -(V * t + U) / (k * t + V)
other = s.cancel(chi.subs(t, inv) * (k * t + V) ** 4)
assert s.Poly(s.gcd(chi, other), t).monic().as_expr() == true


# Work in the quadratic algebra and take the trace by summing over t and 1-t.
def reduce(z):
    a, b = s.fraction(s.cancel(z))
    return s.rem(a * s.invert(b, true, t), true, t)


adj = (M + t * B).adjugate()
weight = (U + (1 - t) * V) / ((1 - 2 * t) * s.diff(chi, t))
tensor = adj.applyfunc(lambda v: reduce(v * weight))
C = (tensor + tensor.subs(t, 1 - t)).applyfunc(s.expand)
assert C == (2 * d * d.T + d * f.T + f * d.T + 3 * f * f.T) / 5
assert C.rank() == 2 and C.trace() > 0 and C.trace() ** 2 > (C * C).trace()
print("Full rank 26. M_SS, U, V, k:", M[3, 3], U, V, k)
print("Pencil", s.factor(chi))
print("Involution gcd", true)
print("Rank-two test", C.trace(), C.trace() ** 2 - (C * C).trace())

# A line in the dual space gives a four-sheeted simply branched cover.
a = s.Symbol("a")
minor = s.expand((M + t * B)[:4, :4].det())
assert s.expand(2085136 * minor - 15 * (142140 * t**2 + 64952 * t + 23879)) == 0
assert s.gcd(chi, minor) == s.gcd(chi, U + t * V) == 1
pencil = s.expand(a * (chi + minor) - minor)
disc = s.discriminant(pencil, t)
assert s.degree(disc, a) == 6 and s.gcd(disc, s.diff(disc, a)) == 1
assert s.Poly(chi, t).count_roots() == 4
print("Principal minor", s.factor(minor))
print("Dual line has six simple branch values. Sample pencil has four real roots.")
