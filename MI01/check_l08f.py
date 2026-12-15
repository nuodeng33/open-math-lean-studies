"""L08f: integer orthant certificate. Python standard library only."""
from itertools import product
from math import comb, prod


class Poly(dict):
    """Sparse Z[x,d,y,r], with lexicographic exponent tuples."""
    @staticmethod
    def coerce(other):
        return other if isinstance(other, Poly) else Poly({(0, 0, 0, 0): other})

    def __add__(self, other):
        out = Poly(self)
        for k, v in self.coerce(other).items():
            out[k] = out.get(k, 0) + v
        return Poly((k, v) for k, v in out.items() if v)

    __radd__ = __add__

    def __neg__(self):
        return Poly((k, -v) for k, v in self.items())

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        out, other = Poly(), self.coerce(other)
        for i, a in self.items():
            for j, b in other.items():
                k = tuple(u + v for u, v in zip(i, j))
                out[k] = out.get(k, 0) + a*b
        return Poly((k, v) for k, v in out.items() if v)

    __rmul__ = __mul__


x, d, y, r = (Poly({tuple(int(i == j) for j in range(4)): 1}) for i in range(4))


def polynomial(large, endpoint, region):
    f = d*y if large else 1-(1-d)*(x+(1-x)*y)
    z = endpoint*((1-d)*f if large else d*(1-f))
    twice_c = -r if region == '-' else 2*x*r
    p = 1+twice_c
    h2 = twice_c+2*(1+x+x*x*f)
    gp = 1+x*(2*f-z)
    # g'' >= 2(f-2z); h2 = 2h. This is 8 (P_lower - x^2).
    return ((2+d)*(h2*h2-4*p*gp)*(h2+2*x*gp)
            - 4*x*(x*h2+2*p)*(2*gp*gp-h2*(f-2*z))-8*x*x)


def orthant(pol, axis, degree, large):
    # On [1,infinity) use v=1+t; on [0,1] use v=t/(1+t)
    # and multiply by (1+t)^degree in the latter case.
    out = Poly()
    for key, val in pol.items():
        j = key[axis]
        assert 0 <= j <= degree
        for i in (range(j+1) if large else range(j, degree+1)):
            nxt = key[:axis]+(i,)+key[axis+1:]
            c = comb(j, i) if large else comb(degree-j, i-j)
            out[nxt] = out.get(nxt, 0)+c*val
    return Poly((k, v) for k, v in out.items() if v)


def check():
    total = nonzero = 0
    for large, endpoint, region in product((0, 1), (0, 1), ('-', '0', '+')):
        p = polynomial(large, endpoint, region)
        degrees = (6 if large else 9, 5, 3, 3)
        for i, (degree, high) in enumerate(zip(degrees, (large, 0, 0, region == '+'))):
            p = orthant(p, i, degree, high)
        assert p and all(v > 0 and type(v) is int for v in p.values())
        total += prod(a+1 for a in degrees)
        nonzero += len(p)
        print(large, endpoint, region, len(p), min(p.values()), max(p.values()))
    print("PASS", nonzero, "positive,", total-nonzero, "zero,", total, "coefficients")


if __name__ == '__main__':
    check()

