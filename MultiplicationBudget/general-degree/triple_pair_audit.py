"""Symbolic check of the three prescribed pairs. Uses shared_hole.py notation."""

from sympy import Rational as QQ

import shared_hole as sh

ring = sh.R
u, v, d, e, h = (ring.gens[i] for i in range(5))
H0, L, E0, Y, Z, N = sh.H, sh.L, sh.E, sh.Y, sh.Z, sh.N
add, mul, inv, scale, ser = sh.add, sh.mul, sh.inv, sh.scale, sh.ser


def neg(f):
    return scale(-1, f)


def shift(f, k):
    return [ring.zero] * k + f[: 14 - k]


def div(f, g):
    return mul(f, inv(g))


psi = ser(1, 0, u - d, v - e)


def head(A, B, r):
    return add(H0, shift(scale(-QQ(1, 4) * r, psi), 4), shift(ser(A / 4, B / 4), 6))


def lower(H):
    T = mul(H, L)
    return div(Z, mul(T, T))[9], div(Z, mul(H, T))[13]


def true_quadratic(a, n, m, ell):
    return (a + ell) ** 2 - 4 * (m + ell * n)


# Z,Y
H = head(QQ(14, 3), ring.zero, QQ(4))
assert lower(H) == (0, -4 * h)
a, n, m = 1, -1, -5
assert (a - 2 * n) ** 2 + 12 == a * a - 4 * m
for ell in (-1, -5):
    assert true_quadratic(a, n, m, ell) == 16
print("Z,Y exact residues and two square coordinates passed")

# Z,N.  H=H0+3 psi.  P=T^2-21H^2 and G=TR+3H^2.
H = add(H0, shift(scale(3, psi), 4))
T = mul(H, L)
assert lower(H) == (0, -21 * h)
R = add(H, shift(scale(-15, psi), 4), scale(3, E0))
P = add(mul(T, T), shift(scale(-21, mul(H, H)), 8))
G = add(mul(T, R), shift(scale(3, mul(H, H)), 4))
Y0 = mul(P, G)
J = div(P, G)
assert (J[6], J[7]) == (-3, -3 * h)
assert J[9] + (u - d) * J[7] + (v - e) * J[6] == -15 * h
assert div(N, mul(T, T, T, H))[13] == -79 * h
assert true_quadratic(0, 3, -21, 0) == 84 and true_quadratic(0, 3, -21, 1) == 73
D = div(N, mul(add(P, shift(scale(7, G), 4)), G))
f = add(D, neg(T), shift(scale(10, H), 4))
assert all(not f[i] for i in range(14) if i not in (8, 10, 11, 12))
assert N == mul(add(T, shift(scale(-10, H), 4), f), add(P, shift(scale(7, G), 4)), G)
print(
    "Z,N recovered octic tag, both lower residues, two positive square coordinates and exact D through residue passed"
)
print("Z,N f4,f2,f1,f0", *[f[i] for i in (8, 10, 11, 12)])

# Y,N.  H=Hc.  First factor degree 24 has additional coefficient -1 on G.
H = add(H0, scale(3, E0))
T = mul(H, L)
S = div(N, Y)
assert S[13] == 11 * h
assert all(not s for i, s in enumerate(add(S, neg(T))) if i not in (12, 13))
assert (6 - 2 * (-6)) ** 2 - 864 == 6**2 - 4 * 144
assert (-6 - 6) ** 2 - 44 == 100
assert (-1) * (-6 - 6 + 1) == 11
assert all((ell + 18) ** 2 - 864 > 0 for ell in (12, 13))
print("Y,N common V test and discriminant passed")
R = add(H, scale(-12, E0))
G = add(mul(T, R), shift(scale(-6, mul(H, H)), 4))
Y1 = add(Y, shift(neg(mul(G, G)), 4))
D = div(N, Y1)
f = add(D, neg(T), shift(neg(H), 4))
assert all(not f[i] for i in range(14) if i not in (8, 10, 11, 12))
assert N == mul(add(T, shift(H, 4), f), Y1)
print("Y,N f4,f2,f1,f0", *[f[i] for i in (8, 10, 11, 12)])
