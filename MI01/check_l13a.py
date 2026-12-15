"""L13a: exact certificate for the balanced signed allocation, no dependencies."""
from collections import defaultdict
from math import comb


class Poly(dict):
    """Sparse Z[w,n,l]."""
    @staticmethod
    def coerce(x):
        return x if isinstance(x, Poly) else Poly({(0, 0, 0): x})

    def __add__(self, other):
        a = defaultdict(int, self)
        for k, v in self.coerce(other).items():
            a[k] += v
        return Poly((k, v) for k, v in a.items() if v)

    __radd__ = __add__

    def __neg__(self):
        return Poly((k, -v) for k, v in self.items())

    def __sub__(self, other):
        return self + (-self.coerce(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        a = defaultdict(int)
        other = self.coerce(other)
        for (i, j, k), v in self.items():
            for (x, y, z), u in other.items():
                a[i+x, j+y, k+z] += v*u
        return Poly((k, v) for k, v in a.items() if v)

    __rmul__ = __mul__

    def __pow__(self, m):
        if m == 0:
            return Poly.coerce(1)
        h = self ** (m//2)
        return h*h*self if m % 2 else h*h


w, n, l = (Poly({tuple(int(i == j) for j in range(3)): 1}) for i in range(3))


def factors():
    p, D = 1+n, 6-5*l
    c, v, r = p-l*n, 3*l*n**2, l*(1+3*n)
    U = 3*p**2
    G, W = 1+w+w**2, 1+w+w**2+w**3
    H = 3*p+l*(G-3*p)
    B = H*W**2
    g = p*W-4*l*n*w**3
    b = U+D*(c+v)
    e = (U-D*r)*w**4+D*(c+v+r)
    a = U*w*B+D*(16*v*w**3*H+3*g**2)
    return b**3*e*B**4-a**4, D


def divide(poly, axis, a, b):
    """Exact division by a-b*variable on the indicated axis."""
    rows = defaultdict(dict)
    for key, v in poly.items():
        rows[key[:axis]+key[axis+1:]][key[axis]] = v
    out = Poly()
    for key, row in rows.items():
        prev = 0
        for i in range(max(row)+1):
            cur, rem = divmod(row.get(i, 0)+b*prev, a)
            assert rem == 0
            if cur:
                out[key[:axis]+(i,)+key[axis:]] = cur
            prev = cur
        assert prev == 0
    return out


def transform(poly, axis, degree, a, b, d):
    """Substitute x=(a+b*t)/(1+t)/d, multiply by d^degree(1+t)^degree."""
    out = defaultdict(int)
    for key, val in poly.items():
        j = key[axis]
        assert 0 <= j <= degree
        for k in range(j+1):
            coeff = comb(j, k) * a**(j-k) * b**k * d**(degree-j)
            if coeff:
                for u in range(degree-j+1):
                    out[key[:axis]+(k+u,)+key[axis+1:]] += val*coeff*comb(degree-j, u)
    return Poly((k, v) for k, v in out.items() if v)


def check():
    poly, D = factors()
    Q = divide(divide(divide(poly, 0, 1, 1), 0, 1, 1), 2, 6, 5)
    assert (w-1)**2*D*Q == poly
    dims = tuple(max(idx[j] for idx in Q) for j in range(3))
    assert dims == (34, 12, 11)
    mid = transform(Q, 1, 12, 0, 1, 3)
    for a, b in [(0, 3), (3, 6)]:
        r = transform(mid, 2, 11, a, b, 5)
        assert all(type(v) is int and v > 0 for v in r.values())
        # Strict constant coefficient in w, including endpoints in n and l.
        for j in (0, 12):
            for k in (0, 11):
                assert r.get((0, j, k), 0) > 0
                # The leading coefficient in w need not be nonzero at l=0.
                if a or k:
                    assert r.get((34, j, k), 0) > 0
        size = 35*13*12
        print(f"l=[{a}/5,{b}/5]: {len(r)} positive, {size-len(r)} zero, {size} total")
    print("PASS: exact divisibility, nonnegative orthant coefficients and strict endpoints")


if __name__ == "__main__":
    check()
