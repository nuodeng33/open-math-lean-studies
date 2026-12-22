"""Polynomial identities and the endpoint coordinates of the B ending."""

from sympy import Matrix, cancel, expand, symbols

if not __debug__:
    raise RuntimeError("enable assertions")

X, u, v, z, d, e, b = symbols("X u v z d e b")
lam, mu, nu, A, B, C = symbols("lam mu nu A B C")
p, q, l, m, s, c, j, w, wH = symbols("p q l m s c j w wH")
S = X**2
H = X**8 + u * X**6 + v * X**5 + z * X**3
L = X**4 + d * S + e * X
U, V = u - 2 * d, v - 2 * e
h = z - u * e - v * d + 2 * d * e
r, t, n = d * (U + d), e * (V + e) - d * d * (U + d), -e * d * (U + d)
K = r * L + t * S + n * X
assert expand(L**2 - H + U * L * S + V * L * X + h * X**3 - K) == 0
alpha, gamma, chi = 3 * u + 2 * d, 3 * v + 2 * e, 3 * (z - u * v) - 2 * d * e
assert expand(24 * h - 15 * U * V - alpha * gamma - 8 * chi) == 0
Z = A * L * S + B * L * X + C * X**3
T = H * L + Z
prefix = {A: mu - (d + U) * lam, B: nu - (e + V) * lam, C: -h * lam}
Hold = H + lam * X**4 + mu * S + nu * X
assert expand(Hold * L - T.subs(prefix) - lam * H - lam * K) == 0
print("L^2, h, prefix normalization OK")

# Drop the independent E readout on F. It adds the same term to both sides.
F = (T + p * H + q * L + l * S + m * X) * (H + s * L + c * S + j * X) + w * T + wH * H
G = T + b * L * X
R, W0, W1, b1, b2 = symbols("R W0 W1 b1 b2")
G += R * H + W0 * L + W1 * S + b1 * X + b2
top = {i: expand(G).coeff(X, i) for i in (10, 9, 7, 8)}
assert top == {10: u + d, 9: v + e, 7: z + u * e + v * d, 8: d * u + R}
for i, expected in ((30, alpha), (29, gamma), (27, chi + alpha * gamma)):
    term = sum(
        expand(F).coeff(X, k) * expand(G).coeff(X, i - k) for k in range(i - 12, 21)
    )
    assert expand(term - expected) == 0
print("top coefficients of G and FG OK")

P, D, J = p + s, c - s * U, j + B - s * V
q4 = q + p * s + w + s * r
q2 = l + p * c + s * t + A * s
q1 = m + p * j + s * n + B * s
q0 = wH + A * D + q * s
eta = A * (J - B) + B * D + C * s
ls = B * (J - B) + s * r * A + q * D + s * l + A * w
lx = s * r * B + C * c + q * (J - B) + s * m + B * w
x3 = s * (t * B + n * A) - d * C * c - q * s * h + l * j + m * c + C * w
bounded = A * D * (L**2 - H - d * L * S - e * L * X) - A * s * h * X**5
extra = (
    (-s * h * B + s * t * A + C * j + l * c) * X**4
    + (s * n * B - e * C * c + m * j) * S
    + q * s * K
)
rhs = (
    H**2 * (L + P)
    + H
    * ((A + D) * L * S + J * L * X + (C - s * h) * X**3 + q4 * L + q2 * S + q1 * X + q0)
    + eta * L * X**3
    + bounded
    + ls * L * S
    + lx * L * X
    + x3 * X**3
    + extra
)
assert expand(F - rhs) == 0
print("full decomposition of F including all E entries OK")

# With high coefficients fixed, determine the q coefficient in the three
# low slots, and check the two high-order contributions from l*j+m*c.
P0, D0, J0, R4, R2, R1 = symbols("P0 D0 J0 R4 R2 R1")
sub = {p: P0 - s, c: s * U + D0, j: s * V - B + J0}
sub[l] = R2 - sub[p] * sub[c] - s * t - A * s
sub[m] = R1 - sub[p] * sub[j] - s * n - B * s
sub[w] = R4 - q - sub[p] * s - s * r
for expr, co in ((ls, D0 - A), (lx, J0 - 2 * B), (x3, -s * h - C)):
    assert expand(expr.subs(sub)).coeff(q) == expand(co)
ljmc = expand((l * j + m * c).subs(sub))
assert ljmc.coeff(s, 3) == expand(2 * U * V)
assert ljmc.coeff(s, 2).coeff(B, 1) == -3 * U
assert ljmc.coeff(B, 2) == 0
print("q coefficients, 2UV s^3, -3U s^2 B OK")

# Restore the first correction.  Along a=0 the previous calculation holds unchanged.
a, xx, yy = symbols("a xx yy")
ph = L + U * S + V * X
Hold2 = H + lam * ph + A * S + B * X
assert expand(Hold2 * L - T.subs(C, -h * lam) - lam * (H + K)) == 0
assert (
    expand(Hold2 * X - H * X - lam * L * X - (A + lam * U) * X**3 - (lam * V + B) * S)
    == 0
)
expr = [
    ls - A * D * (U + d),
    lx - A * D * (V + e) - A * s * h + a * lam,
    x3 - h * A * D + d * A * s * h + a * (A + lam * U),
]
sub[m] -= a
w = [expand(r0.subs(sub)) for r0 in expr]
repl = {C: -h * lam, D0: xx + A, J0: yy + 2 * B}
expected = Matrix([[xx, 0], [yy, lam - s], [h * (lam - s), U * (lam - s) - xx]])
assert all(
    expand(t) == 0
    for t in Matrix([v0.subs(repl) for v0 in w]).jacobian([q, a]) - expected
)
for i, c0 in enumerate((U, V, 2 * U * V)):
    assert expand(w[i]).coeff(s, 3) == expand(c0)
print("first correction, residual matrix and cubic face OK")

# Equations for the two finite rank drops in the a-correction model.
t0, La, QQ, dd, hh, uu, vv, LL = symbols("t0 La QQ dd hh uu vv LL")
r1, r2, r3 = symbols("r1 r2 r3")
f3 = h * La * q + (U * La - xx) * a - r3
for scaled in (True, False):
    la = t0 * LL if scaled else LL
    val = cancel(
        f3.subs({La: la, xx: t0 * r1, q: 1 / t0, a: (t0 * r2 - yy) / (t0 * la)})
        * t0
        * LL
    )
    goal = (
        h * t0 * LL**2 + (U * LL - r1) * (t0 * r2 - yy) - t0 * LL * r3
        if scaled
        else h * LL**2 + (U * LL - t0 * r1) * (t0 * r2 - yy) - t0 * LL * r3
    )
    assert expand(val - goal) == 0
print("finite exceptional matrices OK")

# In the three charts with s tending to infinity, hh and cs are sh and sC.
front = Matrix([uu, vv, 2 * uu * vv])


def solution(F, invars, at):
    assert all(cancel(t) == 0 for t in F.subs(at))
    assert cancel(F.jacobian(invars).det().subs(at)) != 0


solution(
    front + QQ * Matrix([xx, yy, -hh]),
    [xx, yy, hh],
    {xx: -uu / QQ, yy: -vv / QQ, hh: 2 * uu * vv / QQ},
)
solution(
    front + QQ * Matrix([xx, yy, -hh]) - dd * Matrix([0, 1, uu]),
    [QQ, dd, hh],
    {QQ: -uu / xx, dd: vv - uu * yy / xx, hh: -uu * yy - vv * xx},
)
solution(
    front + QQ * Matrix([xx, yy, 0]) + dd * Matrix([0, LL, uu * LL - xx]),
    [QQ, dd, LL],
    {
        QQ: -uu / xx,
        dd: uu * (uu * yy + vv * xx) / xx**2,
        LL: xx * (uu * yy - vv * xx) / (uu * (uu * yy + vv * xx)),
    },
)
print("all three high faces, leading coefficients and transverse Jacobians OK")
print("PASS")
