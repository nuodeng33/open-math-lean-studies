"""Cross-checks the exact formulas in DIVISION-WITH-RESIDUE."""

import sympy as s

A, B, F, beta, xi, zeta, d, k = s.symbols("A B F beta xi zeta d k")
r = [s.Integer(1)]
co = {4: A, 8: B, 10: 1, 11: 1, 12: F}
for i in range(1, 50):
    r.append(s.expand(-sum(v * r[i - j] for j, v in co.items() if i >= j)))
f44, g44 = [s.factor(r[i].subs(A, 1)) for i in (33, 37)]
f56, g56 = [s.factor(r[i].subs(A, 0)) for i in (45, 49)]
assert (f44 + 21 - 24 * B + 6 * F).expand() == 0
assert (g44 - 2 * (17 - 30 * B + 12 * F + 6 * B**2)).expand() == 0
assert (
    g44.subs(F, 4 * B - s.Rational(7, 2)) - 2 * (6 * B**2 + 18 * B - 25)
).expand() == 0
assert (f56 - 2 * (-10 * B**3 + 6 * F**2 + 2 * F)).expand() == 0
assert (g56 + 10 * B * (6 * B * F + B + 2)).expand() == 0
assert s.Matrix([f56, g56]).jacobian([B, F]).det().subs({B: 0, F: 0}) == 80
v = -(k - 1) * beta
e = k * beta
u = (xi - k * d) / (k + 1)
w = u * v + (zeta + k * d * e) / (k + 1)
h = w - u * e - v * d + 2 * d * e
assert s.simplify(h.diff(d) - (3 * k - 1) * (2 * k + 1) * beta / (k + 1)) == 0
assert s.simplify(k * (w - u * v) - (k - 1) * d * e - (k * zeta + d * e) / (k + 1)) == 0
print("44 and 56 residue tails and the common high slope identities verified.")
up, vp, wp, dp, ep, e = s.symbols("u v w d_prime e_prime e")
assert (
    s.simplify(
        s.Matrix([[1, 0, 0, 1], [d, 1, 0, up], [e, 0, 1, vp], [0, e, d, wp]]).det()
        - (wp - up * e - vp * d + 2 * d * e)
    )
    == 0
)
assert (
    s.simplify(
        -(d * e + 3 * dp * ep) / 4
        + (d + 3 * dp) * (e + 3 * ep) / 16
        + 3 * (d - dp) * (e - ep) / 16
    )
    == 0
)
print("Divisor recovery determinant and simultaneous compatibility verified.")
