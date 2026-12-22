"""Exact B and C calculations in PAIR-CHARTS.md."""

from sympy import Matrix, cancel, expand, limit, symbols

if not __debug__:
    raise RuntimeError("enable assertions")

d, e, u, v, h, i, j, k, a, b, m, c0, d0, C, J = symbols(
    "d e u v h i j k a b m c0 d0 C J"
)
X = symbols("X")
S = X**2
L = X**4 + d * S + e * X
P = L + u * S + v * X
H = L * P + h * X**3
omega = i * L * S + j * L * X + k * X**3
D = H * L - omega
G = expand((D + a * H + m * L + C * S + J * X) * (H + b * P + c0 * S + d0 * X))
basis = [
    D * S,
    D * X,
    H**2,
    D,
    H * X**3,
    H * S,
    H * X,
    H,
    X**7,
    L * S,
    L * X,
    L,
    X**3,
    S,
    X,
    X**0,
]
degrees = [14, 13, 16, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]


# Descending reduction with unit leading terms.
def reduce(F):
    Z = {}
    for n, W in sorted(zip(degrees, basis), reverse=True):
        F = expand(F)
        assert F.as_poly(X).degree() <= n
        Z[n] = F.coeff(X, n)
        F -= Z[n] * W
    assert expand(F) == 0
    return Z


R = reduce(G - D * H)
Z = reduce(D * P)
assert Z[11] == -h and Z[7] == -k and Z[16] == 1
N = [expand(R[n] - b * Z[n]) for n in [16, 10, 9, 6, 5, 3]]
c = c0 + b * u
g = d0 + b * v
r = -h * b
assert R[14] == c0 and R[13] == d0 and R[11] == r and R[7] == -b * k
assert expand(N[0] - a) == expand(N[1] - c * a - C) == expand(N[2] - g * a - J) == 0
lhs = [
    N[3] - b * C - a * b * i,
    N[4] - b * J - a * b * j,
    N[5] - c * J - g * C - a * b * k,
]
for value, w in zip(lhs, (c0 + i, d0 + j, r + k), strict=True):
    assert expand(value - m * w) == 0
print("PASS direct 20,12 product expansion")
assert all(
    expand(x - y) == 0
    for x, y in zip(
        [Z[r] for r in (16, 10, 9, 6, 5, 3)],
        [1, -i, -j, 0, h * i - (d + u) * k, -d * (h * i - (d + u) * k)],
        strict=True,
    )
)
print("Canonical Z in B coordinates verified")

X, d, e, u, v, h, om1, om2, om3 = symbols("X d e u v h om1 om2 om3")
S = X**2
L = X**4 + d * S + e * X
Lp = L + u * S + v * X
H = L * Lp + h * X**3
T = H * L - om1 * L * S - om2 * L * X - om3 * X**3
rho = h * om1 - (d + u) * om3
Z = [1, -om1, -om2, 0, rho, -d * rho]
B0 = [H**2, H * S, H * X, L * S, L * X, X**3]


def vector(z):
    return sum(x * y for x, y in zip(z, B0, strict=True))


diff = expand(T * Lp + h * H * X**3 + om3 * X**7 - vector(Z))
assert all(diff.coeff(X, i) == 0 for i in [3, *range(5, 17)])
a, B, c, f = symbols("a B c f")


def q(a, B, c, f):
    return (
        a * a,
        2 * a * c,
        2 * a * f,
        2 * B * c - u * B**2 + 2 * a * B * om1,
        2 * B * f - v * B**2 + 2 * a * B * om2,
        2 * c * f - h * B**2 + 2 * a * B * om3,
    )


lift = a * H + B * L + c * S + f * X
assert (
    expand(
        lift**2
        - vector(q(a, B, c, f))
        - 2 * a * B * T
        - B**2 * H
        - c**2 * X**4
        - f**2 * X**2
    )
    == 0
)
print("TL-prime and q verified modulo the old prefix.")
k4, k5 = symbols("K4 K5")
cq = (u * B**2 - 2 * a * B * om1 + k4) / (2 * B)
fq = (v * B**2 - 2 * a * B * om2 + k5) / (2 * B)
adj = (
    a * B * (2 * om3 - u * om2 - v * om1)
    + 2 * a * a * om1 * om2
    - a * (om1 * k5 + om2 * k4) / B
)
assert (
    cancel(
        q(a, B, cq, fq)[5]
        + (h - u * v / 2) * B**2
        - (v * k4 + u * k5) / 2
        - k4 * k5 / (2 * B**2)
        - adj
    )
    == 0
)
print("Finite b / unbounded B vertical offset verified.")

j, b, c0, f0, t, r, s, U, V, l, A = symbols("j b c0 f0 t r s U V l A")
Ns = symbols("N1:7")
K = [
    y - 4 * n + 4 * b * z
    for y, n, z in zip(q(j, b, c0 + b * u, f0 + b * v), Ns, Z, strict=True)
]
assert expand(K[0] - j**2 + 4 * Ns[0] - 4 * b) == 0
subs = {h: -r * t * t, om3: -s * t * t, b: t ** (-2), u: t * U, v: t * V}
K = [y.subs(subs) for y in K]

c0q = t * K[1] / (2 * A)
f0q = t * K[2] / (2 * A)
assert cancel((t * c0q).subs(A, 2)).limit(t, 0) == -om1
assert cancel((t * f0q).subs(A, 2)).limit(t, 0) == -om2
Q = q(A / t, l / t**2, c0q, f0q)
L0 = [
    limit(cancel((K[i] - Q[i].subs(subs)) * t**w), t, 0).subs(A, 2)
    for i, w in [(3, 3), (4, 3), (5, 2)]
]
checks = [
    (1 + l**2) * U - 2 * l * om1,
    (1 + l**2) * V - 2 * l * om2,
    2 * U * V + r - 2 * om1 * om2 - r * l**2,
]
assert all(expand(x - y) == 0 for x, y in zip(L0, checks, strict=True))
assert (
    expand(Matrix(L0).jacobian([U, V, l]).det().subs({l: 1, U: om1, V: om2})) == -8 * r
)
print("Infinite b scaling and Jacobian -8 r verified.")
