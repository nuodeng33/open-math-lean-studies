"""SpinGain 88-89. Independent right rotations and the two-active-row table."""
from itertools import product
from math import comb
from sg_exterior import (
    EPS, F, M, VIN, W, WIN, dual_column, fm, mul, parity, scale, sumof, wpow,
)
from sg_power import signed_square, witness


def row(s, i, q):
    r = 1 - 3*i
    return s*(r + (q if s == 1 else 0)), -r, s*(r + (q if s == -1 else 0))


def det(a):
    return a[0]*a[2] - a[1]**2


def responses():
    active = 0
    tags = list(product((1, -1), (0, 1), (4, -2)))
    for first, second, sig in product(tags, tags, (1, -1)):
        s, i, _ = first
        t, j, _ = second
        a, b = row(*first), row(*second)
        assert det(a) != 0
        values = set()
        for v in range(15):
            h = [x-v*v*y for x, y in zip(a, b)]
            if not det(h):
                continue
            x, y = i + v*sig*j, -i*s - v*sig*j*t
            values.add(F(x*x*h[2] + y*y*h[0] - 2*x*y*h[1], det(h)))
        if i or j:
            active += 1
            assert len(values) > 1
        else:
            assert values == {0}
    assert active == 96


def check():
    responses()
    J = {}
    odd = [parity(m, 2) for m in M]
    for vi, e, column in zip(VIN, EPS, odd):
        right = dual_column(vi)
        J = sumof(J, scale(F(e, 128), fm(vi, right)))
        assert sumof(fm(vi, WIN), fm(WIN, right)) == scale(96, column)
    assert J[0] == -2 and J == parity(J, 0)
    z0 = sumof(J, scale(2, W))
    n = 10**6
    x = F(167348, 10**12)
    offset = 2160
    m2 = F(9, 8)
    b = wpow(n)
    columns = [scale(n, mul(wpow(n-1), m)) for m in odd]
    z = sumof(scale(n, mul(wpow(n-1), z0)),
              scale(m2/2*comb(n, 2), mul(wpow(n-2), signed_square(odd))))
    r2 = witness(b, z, columns, m2, 10*n, offset, x)
    assert F(459067, 10**6)**2 < r2 < F(459068, 10**6)**2
    print("88-89 PASS. 96 responses, full tables. 0.459067 < lower witness < 0.459068.")


if __name__ == "__main__":
    check()
