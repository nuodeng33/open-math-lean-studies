"""Rectangular digit transforms, independent of the rank bound."""
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

stats = Counter()
rng = Random(651424)


def block(a, b, shape, depth):
    """Integral block algorithm scaled by 3 at each level."""
    r, s, t = shape
    if not depth:
        assert len(a) == len(b) == len(a[0]) == len(b[0]) == 1
        return [[a[0][0]*b[0][0]]]
    u, v, w = (x**(depth-1) for x in shape)
    assert len(a) == r*u and len(b) == len(a[0]) == s*v and len(b[0]) == t*w
    c = [[0]*(t*w) for i in a]
    for i, j, k in product(range(r), range(s), range(t)):
        x = [row[j*v:(j+1)*v] for row in a[i*u:(i+1)*u]]
        y = [row[k*w:(k+1)*w] for row in b[j*v:(j+1)*v]]
        z = block(x, y, shape, depth-1)
        for p, row in enumerate(z):
            for q, elt in enumerate(row):
                c[i*u+p][k*w+q] += 3*elt
        stats["subproducts"] += 1
    return c


def decode(row):
    stride = max(1, max(abs(x).bit_length() for x in row))
    result = 0
    for i, sign in product(range(stride), (-1, 1)):
        val = 0
        for j in range(i, len(row), stride):
            increment = max(0, sign*row[j]) << j
            assert not val & increment
            val |= increment
        result += sign*val
    return result


def test(r, s, t):
    src = [[rng.randint(-5, 5) for _ in range(s)] for _ in range(r)]
    vec = [rng.randrange(1 << (t+1))-(1 << t) for _ in range(s)]
    # -2**t requires t+1 magnitude bits in the signed-magnitude format.
    vec[0] = -(1 << t)
    width = max(abs(x).bit_length() for x in vec)
    signed = [[(-1 if x < 0 else 1)*((abs(x) >> j) & 1) for j in range(width)]
              for x in vec]
    digits = [[sum(h*d for h, d in zip(row, col)) for col in zip(*signed)]
              for row in src]
    result = [decode(row) for row in digits]
    assert result == [sum(h*x for h, x in zip(row, vec)) for row in src]
    stats["negative answers"] += sum(x < 0 for x in result)
    stats["integer outputs"] += len(result)
    stats["products"] += 1


def scaled_checks():
    for shape, depth in product(((4, 2, 2), (2, 4, 2), (2, 2, 4)), (1, 2, 3)):
        r, s, t = (x**depth for x in shape)
        a = [[rng.randint(-5, 5) if i+1 < r and j+1 < s else 0
              for j in range(s)] for i in range(r)]
        b = [[rng.randint(-1, 1) if i+1 < s and j+1 < t else 0
              for j in range(t)] for i in range(s)]
        z = block(a, b, shape, depth)
        for row, result in zip(a, z):
            for col, elt in zip(zip(*b), result):
                assert elt == 3**depth*sum(h*d for h, d in zip(row, col))
                stats["scaled outputs"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    scaled_checks()
    for H in (3, 7, 11, 17):
        for n, d, t in product((H**2-H+1, H**2), (1, H, 2*H), (H, 3*H-1)):
            test(n, d, t)
            test(d, n, t)
    assert Fraction(33, 20)+Fraction(1, 6) == Fraction(109, 60) < Fraction(11, 6)
    assert 6-Fraction(11, 6) == Fraction(25, 6)
    print(dict(stats))
