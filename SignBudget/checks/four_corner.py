"""Rational interval certificate for an attainable fourth-budget constant.

Run with Python 3 and SymPy. No numerical root finder is needed.
The script checks the local realization. The global minimum
requires a separate lower bound.
"""

from fractions import Fraction as Q
from math import comb

import sympy as s


class Box:
    """Closed rational interval with exact arithmetic."""

    def __init__(self, l, h=None):
        self.l, self.h = Q(l), Q(h if h is not None else l)
        assert self.l <= self.h

    def __neg__(self):
        return Box(-self.h, -self.l)

    def __add__(self, rhs):
        r = box(rhs)
        return Box(self.l + r.l, self.h + r.h)

    __radd__ = __add__

    def __sub__(self, rhs):
        return self + -box(rhs)

    def __rsub__(self, lhs):
        return -self + lhs

    def __mul__(self, rhs):
        r = box(rhs)
        p = [u * v for u in (self.l, self.h) for v in (r.l, r.h)]
        return Box(min(p), max(p))

    __rmul__ = __mul__

    def __truediv__(self, rhs):
        r = box(rhs)
        assert r.h < 0 or r.l > 0
        return self * Box(1 / r.h, 1 / r.l)

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        a, b = self.l**n, self.h**n
        lo = 0 if n and n % 2 == 0 and self.l <= 0 <= self.h else min(a, b)
        return Box(lo, max(a, b))

    def inside(self, l, h):
        return Q(l) < self.l and self.h < Q(h)


def box(x):
    return x if isinstance(x, Box) else Box(x)


def evaluate(poly, values):
    out = Box(0)
    for powers, coeff in s.Poly(poly, *values).terms():
        term = box(coeff)
        for v, exponent in zip(values.values(), powers):
            term *= v ** int(exponent)
        out += term
    return out


x, a, b, c, z = s.symbols("x a b c z")
Z = x**2 - 1
H0 = sum(
    (-1) ** (j + 1) * s.Rational(6435 * comb(7, j), 2 * j + 1) * x ** (2 * j + 1)
    for j in range(8)
)
assert H0.subs(x, 1) == -2048 and H0.subs(x, -1) == 2048
p = s.Poly(a * Z**8 - H0 / 429 + Z**7 * (b * x + c), x)
d = [s.Integer(1)]
for k in range(1, 10):
    d.append(
        s.expand(
            (a ** (k - 1) * p.nth(16 - k) - sum(d[i] * d[k - i] for i in range(1, k)))
            / 2
        )
    )
F = s.expand(-65536 * d[9])
G = sum(F.subs(c, 0).coeff(a, 2 * i) * z**i for i in range(5))
assert s.expand(F.subs(c, 0) - G.subs(z, a**2)) == 0

# Recover the double root by the penultimate subresultant and verify
# both defining equations by exact polynomial division.
factors = s.factor_list(s.discriminant(G, z), b)[1]
(D,) = (s.Poly(r, b) for r, e in factors if s.degree(r, b) == 11 and e == 1)
line = s.subresultants(G, G.diff(z), z)[-2]
assert s.degree(line, z) == 1
num, den = s.fraction(s.cancel(-line.coeff(z, 0) / line.coeff(z, 1)))
for q in (G, G.diff(z)):
    deg = s.degree(q, z)
    r = sum(q.coeff(z, j) * num**j * den ** (deg - j) for j in range(deg + 1))
    assert s.Poly(r, b).rem(D).is_zero

# Isolate the required real root without numerical solving.
B = Box(
    "0.40840006046944132719053573472177849331465454",
    "0.40840006046944132719053573472177849331465455",
)
assert D.eval(B.l) * D.eval(B.h) < 0
assert D.count_roots(B.l, B.h) == 1
assert D.count_roots(Q("0.408400060469"), Q("0.408400060470")) == 1
# Convexity in z at the double root. In fact this holds throughout the box.
g4 = evaluate(G.coeff(z, 4), {b: B})
g3 = evaluate(G.coeff(z, 3), {b: B})
g2 = evaluate(G.coeff(z, 2), {b: B})
assert g4.l > 48000 and g3.inside(-16000, 16000) and g2.l > 3300
assert 36 * 16000**2 < 96 * 48000 * 3300
assert 1690 * (1 - B.l) < 1000 < 1691 * (1 - B.h)
zz = evaluate(num, {b: B}) / evaluate(den, {b: B})
A = Box("0.235099686411024650500842", "0.235099686411024650500843")
assert zz.inside(A.l**2, A.h**2)
assert (B * 429 / 131072).inside(
    "0.0013366975856124140118769", "0.0013366975856124140118770"
)
point = {a: A, b: B, c: Box(0)}
assert evaluate(F.diff(b), point).inside("-2.45", "-2.44")
assert evaluate(F.diff(c), point).inside("-2.05", "-2.04")
assert evaluate(F.diff(a, 2), point).inside("734", "735")

# M=S+K/2 for the monic octic polynomial part S of sqrt(m), m=p/a.
m = [evaluate(p.nth(i), point) / A for i in range(17)]
S = [Box(0) for _ in range(8)] + [Box(1)]


def coeff_square(r, j):
    return sum((r[i] * r[j - i] for i in range(max(j - 8, 0), min(j, 8) + 1)), Box(0))


for j in range(7, -1, -1):
    S[j] = (m[8 + j] - coeff_square(S, 8 + j)) / 2


def second(K):
    M = S.copy()
    M[0] += Q(K, 2)
    alpha = M[7] / 2
    e = [m[i] - coeff_square(M, i) for i in range(7)]
    u = -e[6] - alpha**2 * K
    v = -e[5] - alpha * u
    return 4 * K * (alpha * (e[4] + alpha * v) - e[3]) + alpha * u**2 - 2 * u * v


assert second(1).inside(-16, -15)
assert second(2).inside(3, 4)
assert second(12).l > 0 and second(13).h < 0

t = s.symbols("t")
T = s.expand(s.chebyshevt(7, 2 * t - 1) / 8192)
assert T.coeff(t, 7) == 1 and s.degree(T - t**7, t) == 6
print("PASS: double root, global convexity in z at the corner and local realization")
print("D(b) =", D.as_expr())
print("b in", B.l, B.h)
print("429 b/131072 in (0.0013366975856124140118769, 0.0013366975856124140118770)")
print("F_b in (-2.45,-2.44), second(1) in (-16,-15), second(2) in (3,4)")
