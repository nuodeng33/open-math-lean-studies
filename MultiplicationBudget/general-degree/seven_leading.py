"""Rational-interval signs for the last quadratic in SEVEN-TEN.md."""

from itertools import product

import sympy as s

if not __debug__:
    raise RuntimeError("enable assertions")
r, z, A, w = s.symbols("r z A w")
R = s.Rational
B = A - R(3, 2)
theta = -R(3, 2) - A
phi = -5 / A - 2
a = -R(77, 32)
g = a / 3
H = (
    1
    - R(3, 4) * z**3
    - (a + w) / 4 * z**4
    + R(21, 32) * z**6
    + (R(7, 4) * a - w * (1 + B * r / A)) / 4 * z**7
)
L = 1 + z**3
W = w * z**4 * (1 + (1 + B * r / A) * z**3)
D = s.Poly(s.expand((H + W) * H * (L + g * z**4)), z)
inv = [1]
for i in range(1, 15):
    inv.append(-s.expand(sum(D.nth(j) * inv[i - j] for j in range(1, i + 1))))


def inv2(i):
    return s.expand(sum(inv[j] * inv[i - j] for j in range(i + 1)))


q3 = inv2(7)
N = s.expand(inv[10] - s.expand((H * L) ** 2 + 2 * g * z**4 * H**2 * L).coeff(z, 10))
Bq = inv2(10)
aq = s.expand(sum((H + W).expand().coeff(z, i) * inv2(14 - i) for i in range(15)))
beta = A / w
e0 = beta * phi / theta
j = e0 * theta
one = -e0 * aq - (3 + A) * (Bq + q3) - (6 + B) * r * q3 - 3 * N
two = -(2 * e0 + j) * N + (9 + 2 * B) * r**2
three = e0**2 * N - 3 * e0 * r**2
u = three / (3 * e0**2)
vv = (-two - (6 * e0 + j * 2) * u) / (2 * e0 * beta)
F = s.cancel(one + (2 * beta + j) * vv + (15 + 2 * A) * u)
kappa = R(3, 8) - (3 + A) * theta / (A * phi)
a0 = (-5 - s.sqrt(10)) / 2
w0 = a / s.sqrt(24 * kappa.subs(A, a0))
print(a0.evalf(), w0.evalf())
for coeff in s.Poly(F, r).all_coeffs():
    print(coeff, coeff.subs({A: a0, w: w0}).evalf())


# Verify radical signs by rational interval arithmetic on expanded coefficients.
class Interval:
    def __init__(self, l, r=None):
        self.l = R(l)
        self.r = R(r if r is not None else l)
        assert self.r >= self.l

    def __add__(self, y):
        return Interval(self.l + y.l, self.r + y.r)

    def __mul__(self, y):
        vals = [i * j for i, j in product([self.l, self.r], [y.l, y.r])]
        return Interval(min(vals), max(vals))

    def __pow__(self, m):
        if m == 0:
            return Interval(1)
        return self * (self ** (m - 1))

    def __truediv__(self, y):
        assert y.l * y.r > 0
        return self * Interval(1 / y.r, 1 / y.l)

    def __repr__(self):
        return (
            "["
            + str(s.floor(self.l * 10**4) / 10000)
            + ","
            + str(s.ceiling(self.r * 10**4) / 10000)
            + "]"
        )


Ab = Interval(-R(4081138831, 10**9), -R(4081138830, 10**9))
wb = Interval(-R(438014825, 10**9), -R(438014821, 10**9))


def evalInt(f):
    def poly(t):
        return sum(
            (Interval(k) * (Ab**i) * (wb**j) for (i, j), k in s.Poly(t, A, w).terms()),
            Interval(0),
        )

    n, d = s.fraction(s.cancel(f))
    return poly(n) / poly(d)


assert 4 * Ab.l**2 + 20 * Ab.l + 15 > 0 and 4 * Ab.r**2 + 20 * Ab.r + 15 < 0
wb2 = evalInt(a * a / (24 * kappa))
assert 0 < wb.r**2 < wb2.l <= wb2.r < wb.l**2
bounds = [evalInt(coef) for coef in s.Poly(F, r).all_coeffs()]
print("proved intervals", bounds)
assert bounds[0].r < 0 < bounds[-1].l
print("PASS")
