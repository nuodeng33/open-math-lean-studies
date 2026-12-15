"""Formal Laurent verification for the degree-six case in README §3.
Uses Python 3 standard library only. B=N/q and K=q^2.
"""
from collections import defaultdict
from fractions import Fraction as F


class Poly(dict):
    # A monomial is (exponent of a, exponent of K, sorted other factors).
    @staticmethod
    def aspoly(x):
        if isinstance(x, Poly):
            return x
        return Poly({(0, 0, ()): F(x)}) if x else Poly()

    def __add__(self, other):
        out = defaultdict(F, self)
        for m, c in Poly.aspoly(other).items():
            out[m] += c
        return Poly({m: c for m, c in out.items() if c})

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        out = defaultdict(F)
        rhs = Poly.aspoly(other)
        for (i, j, factors), c in self.items():
            for (k, l, terms), d in rhs.items():
                out[(i+k, j+l, tuple(sorted(factors + terms)))] += c * d
        return Poly({m: c for m, c in out.items() if c})

    __rmul__ = __mul__


def ak(i, j):
    return Poly({(i, j, ()): F(1)})


def sym(name):
    return Poly({(0, 0, (name,)): F(1)})


def sq(A, n):
    return sum(v * A.get(n-i, 0) for i, v in A.items())


def check(remainder, allow_delta):
    # a^r K^s = a^(r-s) (Ka)^s. Compare against max(1,K/a^4).
    # Only the magnitude of a matters for the estimates.
    for (r, s, factors), coeff in remainder.items():
        small = ((s < 0 and r <= s) or (s == 0 and r < 0)
                 or (allow_delta and s == 1 and r + 4 < 0))
        assert small, (r, s, factors, coeff)


a, K, delta = ak(1, 0), ak(0, 1), ak(-4, 1)
b, x, y, z = map(sym, ("b", "x", "y", "z"))
d, f = x-a, y-b
M = {i: sym("S%d" % i) for i in [3, 5, 6, 7, 8, 9, 10, 12]}
M.update({14: x, 13: y, 11: z, 16: 1})
for i in (0, 1, 2, 4):
    M[i] = K*a*sym("U%d" % i)
M[8] += K*F(1, 2)
M[6] += K*(x*F(1, 2)-a)
M[5] += K*(y*F(1, 2)-b)
M[3] += K*(z*F(1, 2)-a*y-b*x+3*a*b)
B = {12: 1, 10: d, 9: f, 7: z-a*f-b*d}


def C(n):
    return K*sq(B, n)-sq(M, n)+sym("Y%d" % n)


for i in (8, 6, 5, 4, 3, 2, 1):
    B[i] = -F(1, 2)*ak(0, -1)*C(i+12)
    assert not C(i+12)

g1, m5 = 2*b-y, y*F(1, 2)-b
e4 = (delta-5)*F(1, 8)
o5 = g1+f*F(1, 2)
o3 = o5+(g1+f)*F(1, 2)
o1 = o3+(o5+g1+delta*m5)*F(1, 2)-e4*f
for i, weight, expected in (
    (8, 2, -F(1, 2)), (6, 3, -F(1, 2)), (5, 2, o5),
    (4, 4, e4), (3, 3, o3), (2, 5, -(7+3*delta)*F(1, 8)), (1, 4, o1),
):
    check(ak(-weight, 0)*B[i]-expected, i in (4, 2, 1))

check(ak(-6, -1)*C(12)-(21-3*delta)*F(1, 8), True)
check(ak(-7, -1)*C(10)-(12+2*delta)*F(1, 8), True)
check(ak(-7, -1)*(C(10)-d*C(12))-(33-delta)*F(1, 8), True)
print("C10-d C12 forces K/a^4 -> 33")

# From now on K/a^4 -> 33. Keep exactly the terms of a-weight zero.
def limit(P):
    out = Poly()
    for (r, s, factors), coeff in P.items():
        assert r+4*s <= 0, (r, s, factors)
        if r+4*s == 0:
            out += Poly({(0, 0, factors): coeff*F(33)**s})
    return out


assert limit(F(1, 2)*ak(-5, -1)*C(11)) == (53*y-219*b)*F(1, 4)
assert limit(F(1, 2)*ak(-6, -1)*(C(9)-f*C(12))) == (-145*y+612*b)*F(1, 8)
assert 53*612-219*145 == 681
print("C11, C9-f C12 force y -> 0, determinant 681")
