"""Independent finite checks for the character sums and the degree-three cases."""
from itertools import product
from math import isqrt


def prime(p):
    return p > 1 and all(p % a for a in range(2, isqrt(p) + 1))


def table(p, ell):
    assert prime(p) and prime(ell) and ell >= 5 and (p - 1) % ell == 0
    for g in range(2, p):
        log = {pow(g, j, p): j % ell for j in range(p - 1)}
        if len(log) == p - 1:
            return log
    raise ValueError(p)


def moments(p, ell):
    log = table(p, ell)
    count = 0
    for t in range(2, p):
        x, y = log[t], log[(1 - t) % p]
        terms = [(log[z], log[z - 1], log[(z - t) % p]) for z in range(2, p) if z != t]
        assert tuple(sum(row[i] for row in terms) % ell for i in range(3)) == (
            -x % ell, -y % ell, (-x - y) % ell
        )
        matrix = ((-x*x, -x*y, -x*x), (-x*y, -y*y, -y*y), (-x*x, -y*y, -x*x-y*y))
        for i, j in product(range(3), repeat=2):
            assert sum(row[i]*row[j] for row in terms) % ell == matrix[i][j] % ell
        for a, b, c in product(range(1, ell), repeat=3):
            if (a + b + c) % ell == 0:
                continue
            if ell > 13 and (a != 1 or (b * c + t) % 11):
                continue
            values = [(a*u + b*v + c*w) % ell for u, v, w in terms]
            q = ((a+c)*x - (b+c)*y)**2 + 4*a*b*x*y
            coeff = (p - 3) * sum(v*v for v in values) - sum(values)**2
            assert (coeff - q) % ell == 0
            count += 1
    print("moment", p, ell, "triples compared", count)


def elliptic(r, p):
    assert prime(p) and p > 3 and r * (r + 1) % p
    h = 2 * (r-1) * pow(r+1, -1, p) % p
    assert (h*h - 4) % p != 0
    y2 = [0]*p
    for x in range(p):
        y2[x*x % p] += 1
    points = 2 + sum(y2[(x+2) * (x**3-3*x+h) % p] for x in range(p))
    a = p + 1 - points
    assert a % p != 0
    return p, a, a*a - 4*p


def low():
    print("r p1 a1 Delta1 p2 a2 Delta2")
    for r, p, q in [(3, 5, 7), (-3, 5, 7), (9, 7, 11), (27, 5, 11), (-27, 5, 7)]:
        h1, h2 = elliptic(r, p), elliptic(r, q)
        discr = h1[2] * h2[2]
        assert isqrt(discr)**2 != discr
        print(r, *h1, *h2)
    pairs = set()
    for i in [-3,-2,-1,0,1,2,3]:
        a, b = 3**max(i, 0), 3**max(-i, 0)
        for s in [-1, 1]:
            if s * a == -b:
                continue
            pairs.add((s * a, b))
    assert len(pairs) == 13
    assert {s*max(abs(s), b)//abs(s) for s, b in pairs} == {1,3,-3,9,-9,27,-27}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Do not use -O")
    for p, ell in [(11,5), (31,5), (29,7), (23,11), (53,13), (59,29), (233,29), (349,29)]:
        moments(p, ell)
    low()
