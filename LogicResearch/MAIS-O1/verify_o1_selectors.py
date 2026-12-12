"""Finite replay of selector clauses, word reduction and recombination.
No construction of an asymptotically fast circuit or PA proof is used.
"""
from itertools import product
from random import Random
from math import isqrt


def bits(n, width):
    return tuple((n >> i) & 1 for i in range(width))


def matches(word, ref):
    return all(bool(v) if digit else not v for v, digit in zip(word, ref))


def selectors():
    rng = Random(261101104)
    tested = cases = 0
    for b, count in [(1, 16), (2, 512), (3, 512)]:
        q = 1 << b
        binary = [bits(n, b) for n in range(q)]
        table = [[matches(x, w) for w in binary] for x in binary]
        assert all(sum(t) == 1 for t in table)
        for iteration in range(count):
            cells = (bits(iteration, 4) if b == 1 else
                     tuple(rng.randrange(q) for _ in range(q*q)))
            # A truth table for Z is a set of possible labels. Intersect
            # the consequents of exactly those clauses whose address fires.
            for x, y in product(range(q), repeat=2):
                allowed = set(range(q))
                for i in range(q):
                    for j in range(q):
                        if table[x][i] and table[y][j]:
                            out = cells[q*i+j]
                            allowed &= {z for z in range(q) if table[z][out]}
                for z in range(q):
                    assert (z in allowed) == (z == cells[q*x+y])
                    cases += 1
            tested += 1
    print("selector tables", tested, "assignments", cases)


def prime_above(n):
    for t in range(n+1, 2*n):
        if all(t % k for k in range(2, isqrt(t)+1)):
            return t
    raise AssertionError(n)


def convolution(width, x, y):
    h = (width-1).bit_length()
    d = (width+h-1)//h
    radix = 1 << h
    p = prime_above(1 << (3*h))
    s = 3*h+1
    recip = (1 << (2*s))//p

    def reduce_product(a, b):
        z = a*b
        approx = (z*recip) >> (2*s)
        assert 0 <= z//p-approx <= 1
        rem = z-approx*p
        return rem-p if rem >= p else rem

    parts = [0, 0, 0]
    for k in range(2*d-1):
        v = 0
        for i in range(max(0, k-d+1), min(k+1, d)):
            a = (x >> (h*i)) % radix
            b = (y >> (h*(k-i))) % radix
            v = (v+reduce_product(a, b)) % p
        assert v < 1 << (3*h)
        shifted = v << (h*k)
        assert parts[k % 3] & shifted == 0
        parts[k % 3] |= shifted
    assert sum(parts) == x*y


if __name__ == "__main__":
    selectors()
    rng = Random(415)
    total = 0
    for w in list(range(4, 35))+[64, 95, 128, 257]:
        for a, b in [(0, (1 << w)-1), ((1 << w)-1, (1 << w)-1)] + [
                (rng.getrandbits(w), rng.getrandbits(w)) for _ in range(40)]:
            convolution(w, a, b)
            total += 1
    print("modular digit products incl. carry and group recombination", total)
