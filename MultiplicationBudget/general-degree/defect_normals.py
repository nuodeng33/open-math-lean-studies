"""Two transverse functionals on all seven quotient entries, at variable x_3."""

from sympy import Rational, cancel, symbols

import residue_five as m
import residue_secondary as s
import residue_six as r

U, V, h, d, e, al = r.U, r.V, r.h, r.d, r.e, r.alpha
X = symbols("X")
K = 2 * U * V
x = m.xx
S0 = {"zz": -X, "yy": 0, "xx": X}


def L(z):
    return (r.reduced(z)).subs(S0)


A = L(x * r.a1 + r.a0)
B = L(x * r.b1 + r.b0)
D = L(r.e3)
W = L(r.e1)
Dz = cancel(B / X - D + h * (W - A / X) / K)
Lam = 3 * X**2 - 2 * X
eps = lambda t: s.err(t, 7 if t <= 6 else 6)
E = (
    (eps(3) - (m.v - m.e) * eps(6) - (m.u - m.d) * eps(5))
    + x
    * (s.value(s.Jd, 29, 4) + m.e * s.value(s.Jd, 26, 4) + m.d * s.value(s.Jd, 27, 4))
    + 2 * x * m.C[21][13]
)
F = eps(7) - m.v * eps(10) - m.u * eps(9)
lo = cancel(-Lam * Dz + X * A + L(m.V * eps(6) + m.U * eps(5)))
hi = cancel(-Lam * Dz + L(m.V * eps(10) + m.U * eps(9)))
E0, L0 = L(E), L(F)
n3 = cancel(E0 + Rational(9, 14) * lo)
n7 = cancel(L0 + Rational(2, 7) * hi)

# The three differences are independent of the second scale's growing entries.
Rlo = n3 - Rational(9, 14) * (3 * X - 2) * X * h / K * (
    V * (3 * r.p - r.E2) + U * (3 * r.q - r.E3)
)
Rhi = n7 - Rational(2, 7) * X * ((3 * X - 2) * h / K - X) * (
    V * (3 * r.p - r.E2) + U * (3 * r.q - r.E3)
)
slots = {r.f1, r.f2, r.f4, r.t, r.b, r.p, r.q, r.E0, r.E2, r.E3, symbols("E4")}
assert cancel(Rlo).free_symbols.isdisjoint(slots)
assert cancel(Rhi).free_symbols.isdisjoint(slots)
assert cancel(n3.subs(X, Rational(2, 3)) + Rational(8, 3) * U * V * al**2) == 0
assert cancel(L0 + U * V * al**2 * (2 * X + 1) / 2) == 0
print("both normal controls before the divisor limit verified")
ratio = Rational(9, 14)
assert 2 * ratio / (3 * ratio - 2) == -18
assert 3 - 2 / ratio > -Rational(4, 5)
print("both simple roots lie in the available range of the shift")
