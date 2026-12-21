"""Symbolic audit of the lift of the six-product A space. Requires SymPy."""

from sympy import Matrix, cancel, expand, limit, symbols

if not __debug__:
    raise RuntimeError("enable assertions")


def mul(P, Q):
    out = {}
    for i, v in P.items():
        for j, w in Q.items():
            out[i + j] = out.get(i + j, 0) + v * w
    return out


def add(*Ps):
    return {i: sum(P.get(i, 0) for P in Ps) for i in set().union(*Ps)}


def scale(c, P):
    return {i: c * y for i, y in P.items()}


def zero(x):
    assert cancel(x) == 0, x


a, b, c, d, e, r, s, z, x, y = symbols("a b c d e r s z x y")
# Eliminate d', e' using r,s.
dp = r + a - d
ep = s + b - e
k0 = d * ep + e * dp - c
k = k0 - 2 * z * (1 - z) * r * s
H = {8: 1, 6: a, 5: b, 3: c}
L = {4: 1, 2: d, 1: e}
J = {4: 1, 2: dp, 1: ep}
D = {6: r, 5: s, 3: k}
R1 = add(H, scale(z, D))
R2 = add(H, scale(1 - z, D))
P = mul(mul(H, L), J)
W = add(P, scale(-1, mul(R1, R2)))
for i in [16, 15, 14, 13, 11]:
    zero(W.get(i, 0))
print("Two octics and the degree-11 row. PASS")

# Four independent upper equations of (7), with unrestricted W entries.
w12, w10, w9, w7, eta = symbols("w12 w10 w9 w7 eta")
g = (
    eta * (w7 - c * w12 - b * (w10 - a * w12) - a * (w9 - b * w12))
    - z * z * r * s * (x + y)
) / (k - b * r - a * s)
K = {4: eta * w12, 2: eta * (w10 - a * w12) - g * r, 1: eta * (w9 - b * w12) - g * s}
G = {4: g, 2: z * z * r * x, 1: z * z * s * y}
test = add(mul(H, K), mul(D, G))
for i, w in [(12, w12), (10, w10), (9, w9), (7, w7)]:
    zero(test[i] - eta * w)
zero(limit(g, z, "oo") + (x + y) / 2)
# In the limiting projection the eta W terms in F vanish.
gg = -(x + y) / 2
F = {4: 1, 2: d - gg * r, 1: e - gg * s}
G[4] = gg
M = scale(
    1 / (1 - 2 * z) ** 2,
    add(scale(z * (z - 1), mul(F, F)), mul(F, G), scale(-1, mul(G, G))),
)
p, q = (2 * d - a) / r, (2 * e - b) / s
for j, A, B, expected in [
    (6, a, r, p + 2 * x + y + x * x + 2 * x * y),
    (5, b, s, q + x + 2 * y + y * y + 2 * x * y),
]:
    proj = 4 * ((M[j] - A * M[8]) / B - (M[3] - c * M[8]) / k)
    zero(limit(proj, z, "oo") - expected)
u, v, p, q = symbols("u v p q")
xx = (u - 1 + v) / 2
yy = (u - 1 - v) / 2
one = p + 2 * xx + yy + xx * xx + 2 * xx * yy
two = q + xx + 2 * yy + yy * yy + 2 * xx * yy
zero(one - two - (u * v + p - q))
zero(2 * (one + two) * u * u - (3 * u**4 + (2 * p + 2 * q - 3) * u**2 - u**2 * v**2))
print("Four linear rows, projected limits and quartic reduction. PASS")

A, B = symbols("A B")
aa, bb, cc = R1[6], R1[5], R1[3]
d1, e1 = (A - 4 * aa) / 3, (B - 4 * bb) / 3
s1, t1 = aa + d1, bb + e1
k1 = cc + aa * e1 + bb * d1
C = 4 * (cc - aa * bb) - 3 * d1 * e1
h = cc - aa * e1 - bb * d1 + 2 * d1 * e1
zero(expand(C).coeff(z, 3) - 8 * r * s)
zero(expand(h).coeff(z, 3) - 2 * r * s)
Dtop = {12: 1, 10: s1, 9: t1, 7: k1}
row = mul(Dtop, R1)[15]
zero(row - (2 * cc + 2 * (aa * B + bb * A) / 3 - 10 * aa * bb / 3))
A0 = symbols("A0")
for expr, expect in [(row, 4 * r * s + 2 * s * A0 / 3), (h, s * (2 * r - 11 * A0 / 9))]:
    zero(limit(expr.subs({A: A0 * z**2, B: 0}) / z**3, z, "oo") - expect)
print("Cubic prescription and centered extra pivot. PASS")

# Products of (10) as polynomials in the common new direction.
mu, nu, beta, lamb, delta = symbols("mu nu beta lamb delta")
alpha = (mu - lamb) * z * beta / (1 - 2 * z)
f20 = delta * (1 - 2 * z + alpha + (mu - lamb) * beta)
g24 = delta**2 * z * beta * (mu - nu)
zero(alpha * (1 - 2 * z) - (mu - lamb) * z * beta)
zero(delta**2 * (alpha * (1 - 2 * z) - (nu - lamb) * z * beta) - g24)
t, d0, om = symbols("t d0 om")
subs = {lamb: z**8, delta: t**30 * d0 / (1 - 2 * z), beta: t**30 * om}
v20 = f20.subs(subs).subs(z, u / t)
v24 = g24.subs(subs).subs(z, u / t)
zero(limit(v20 / t**30, t, 0) - d0)
zero(limit(v20 * v24 / t**121, t, 0) - d0**3 * om * (mu - nu) / (4 * u))
limit_map = Matrix(
    [d0**2, d0**3 * om * (mu - nu) / 4, 2 * d0 * (4 * r * s + 2 * s * A0 / 3)]
)
det = limit_map.jacobian([d0, om, A0]).det().subs({d0: 1, A0: -6 * r})
zero(det - 2 * s * (mu - nu) / 3)
print("Two separated heads and three simultaneous implicit pivots. PASS")
