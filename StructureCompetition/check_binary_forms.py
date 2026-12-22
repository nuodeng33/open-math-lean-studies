"""Exact checks of identities used in the binary-form arguments.

The proofs of real-rootedness and the eventual classification do not
require checking individual degree instances.
"""

from math import comb

import sympy as s

if not __debug__:
    raise RuntimeError("enable assertions")
x, y, z, w, b, t = s.symbols("x y z w b t", real=True)
A = x + s.I * y
B = z + s.I * w


def abssq(u):
    return s.expand(u * s.conjugate(u))


assert (
    s.expand(
        abssq(A**2 - B**2)
        + 4 * abssq(A * B)
        - abssq(A**2 + B**2)
        - 8 * (y * z - x * w) ** 2
    )
    == 0
)
assert (
    s.expand(abssq(A * B) - s.re(B**2 * s.conjugate(A) ** 2) - 2 * (y * z - x * w) ** 2)
    == 0
)
print("PASS: both complex Gaussian integrand identities")


def bp(f, g, d):
    F = s.Poly(f, x, y)
    G = s.Poly(g, x, y)
    return sum(F.nth(d - i, i) * G.nth(d - i, i) / comb(d, i) for i in range(d + 1))


r = x * x + y * y


def R(p):
    return x * s.diff(p, y) - y * s.diff(p, x)


F4 = 8 * t**2 - 8 * t + 1
F5 = 16 * t**2 - 20 * t + 5
norms = {
    3: t * ((4 * t - 3) ** 2 + 3),
    4: F4**2 + (2 - 8 * t) ** 2 / 6 + 1,
    5: t * (F5**2 + 10 * (1 - 2 * t) ** 2 + 5),
}
derivs = {
    3: 12 * (2 * t - 1) ** 2,
    4: 16 * (2 * t - 1) * F4 + s.Rational(8, 3) * (8 * t - 2),
    5: F5 * (80 * t * t - 60 * t + 5) + 10 * (1 - 2 * t) * (1 - 6 * t) + 5,
}
for d in (3, 4, 5):
    P = sum(
        val * (b * x) ** j * r ** ((d - j) // 2)
        for (j,), val in s.Poly(s.chebyshevt(d, z), z).terms()
    )
    assert s.expand(bp(P, P, d) - norms[d].subs(t, b * b)) == 0
    assert s.expand(s.diff(norms[d], t) - derivs[d]) == 0
    assert s.expand(bp(P, R(R(P)), d) + bp(R(P), R(P), d)) == 0
print("PASS: degree 3, 4, 5 comparison norms, derivatives and rotation identity")
for d in range(3, 17):
    for j in range(d // 2 + 1):
        harmonic = s.re((x + s.I * y) ** (d - 2 * j)).expand() * r**j
        assert bp(harmonic, harmonic, d) == s.Rational(
            2 ** (d - 1 + int(d == 2 * j)), comb(d, j)
        )
print("PASS: harmonic weights in degrees 3 through 16")
