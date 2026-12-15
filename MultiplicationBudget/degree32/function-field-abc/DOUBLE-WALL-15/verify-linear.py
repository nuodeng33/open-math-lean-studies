"""Exact field and polynomial tests for LINEAR.md. Python standard library."""
from fractions import Fraction
from itertools import permutations


class Poly(dict):
    # Keys (power of g, power of B), reduce B^2 = 6B - 2 in Q[B].
    @staticmethod
    def of(value):
        if isinstance(value, Poly):
            return value
        return Poly({(0, 0): Fraction(value)}) if value else Poly()

    def __add__(self, other):
        result = Poly(self)
        for key, value in Poly.of(other).items():
            result[key] = result.get(key, 0) + value
            if not result[key]:
                del result[key]
        return result

    __radd__ = __add__

    def __neg__(self):
        return Poly({key: -v for key, v in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        result = Poly()
        for (i, j), a in self.items():
            for (k, l), b in Poly.of(other).items():
                if j+l == 2:
                    result += Poly({(i+k, 0): -2*a*b, (i+k, 1): 6*a*b})
                else:
                    result += Poly({(i+k, j+l): a*b})
        return result

    __rmul__ = __mul__

    def degree(self):
        return max((i for i, _ in self), default=-1)

    def lead(self):
        d = self.degree()
        return Poly({(0, j): c for (i, j), c in self.items() if i == d})

    def inv(self):
        assert self.degree() == 0
        a, b = self.get((0, 0), 0), self.get((0, 1), 0)
        out = (a + 6*b - b*B) * (Fraction(1) / (a*a+6*a*b+2*b*b))
        assert self*out == Poly.of(1)
        return out

    def __mod__(self, other):
        rem = self
        inv = other.lead().inv()
        while rem.degree() >= other.degree():
            mon = Poly({(rem.degree()-other.degree(), 0): Fraction(1)})
            delta = rem.lead()*inv*mon*other
            rem -= delta
            assert rem.degree() < delta.degree()
        return rem


def coprime(u, v):
    degrees = [u.degree()]
    while v:
        degrees.append(v.degree())
        u, v = v, u % v
    assert u.degree() == 0, degrees
    print("gcd degrees", degrees)


def det(rows):
    out = Poly()
    for perm in permutations(range(len(rows))):
        term = 1
        for i, j in enumerate(perm):
            if sum(k > j for k in perm[:i]) % 2:
                term = -term
            term *= rows[i][j]
        out += term
    return out


half = Fraction(1, 2)
B = Poly({(0, 1): Fraction(1)})
G = Poly({(1, 0): Fraction(1)})
C = 1-2*B
E = 2-5*B
K = E-B*B+C*B
S = K+E+B*C
assert S and K and E


def zero_q(skip):
    # Rows 11,13,12 for Q=R=0. Columns D,F,G,j.
    all_rows = [[1, 1, C, B], [B, C, K, E], [1, B, E, C]]
    cols = [i for i in range(4) if i != skip]
    mat = [[row[i] for i in cols] for row in all_rows]
    rhs = [-E*K, 0, -K*K*half]
    den = det(mat)
    numer = [Poly() for _ in range(4)]
    for i, col in enumerate(cols):
        numer[col] = det([row[:i]+[b]+row[i+1:] for row, b in zip(mat, rhs)])
    if not den:
        assert any(numer)
        print("inconsistent linear system", skip)
        return
    d, f, g, j = [v*den.inv() for v in numer]
    assert d+f+C*g+B*j+E*K == Poly()
    assert B*d+C*f+K*g+E*j == Poly()
    assert d+B*f+E*g+C*j+K*K*half == Poly()
    assert C*d+E*f+K*j+half*g*g
    print("row 14 nonzero", skip)


zero_q(0)
zero_q(1)
x0 = B*G+K*C+half*E*E
y0 = G+K*B+E*C
a = G*(2*S+G)+B*S*S
b = G*S*(x0+y0)+G*G*y0+S*S*(C*G+E*K)
coprime(a, b)
j = -b                       # a times j
y = j+a*y0                   # a times Y
x = S*(j+a*x0)+G*y           # S a times X
r = G*(x+B*S*y)+S*S*(C*j+a*(G*E+half*K*K))   # S^2 a times R
assert not G*(x+S*y)+S*S*(B*j+a*(G*C+E*K))
coprime(a*r-2*x*y, G*r+S*G*(B*x+S*C*y)+S*S*S*(E*j+K*G*a))
