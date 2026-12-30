"""Transfer of an active marked pair via two commuting rotations.

Independent of the geometric WIT argument. This checks 9 x 9 derivatives
for all single and paired marked columns, over the integers.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import comb
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "SpinGain"))
from sg_exterior import EPS, WIN, VIN, dual_column, mul, scale, shift, sign, sumof


def norm(a):
    return {k: F(2*v, 2**(k.bit_count()//2)) for k, v in a.items()}


def integer(a):
    assert all(v.denominator == 1 for v in a.values())
    return {k: int(v) for k, v in a.items()}


def star(a):
    return {255-m: sign(m, 255-m)*v for m, v in a.items()}


W = integer(norm(WIN))
T = [integer(norm(t)) for t in VIN]
assert star(W) == W
assert [star(dual_column(t)) for t in T] == [scale(-e, t) for t, e in zip(T, EPS)]
K = (3, 4, -1, -2)
H = (4, -3, -2, 1)


def derive(a, rows):
    out = defaultdict(int)
    for m, c in a.items():
        rem = m
        while rem:
            h = rem & -rem
            rem -= h
            i = h.bit_length()-1
            row = rows[i//4]
            dest = 1 << (4*(abs(row)-1)+i%4)
            if m & dest:
                continue
            exponent = (m & (h-1)).bit_count() + ((m-h) & (dest-1)).bit_count()
            out[m-h+dest] += (-1)**exponent * (1 if row > 0 else -1)*c
    return {k: v for k, v in out.items() if v}


def contract(a, b):
    out = defaultdict(int)
    for k, v in a.items():
        if k >> 8 in b:
            out[k & 255] += v*b[k >> 8]
    return {k: v for k, v in out.items() if v}


def cosine(p, j):
    if j % 2:
        return F(0)
    return F(sum(comb(p, q)*(2*(p-2*q))**j for q in range(p+1)), 2**p)


def data(r, s):
    def at(p, q):
        return cosine(p, r)*cosine(q, s)*(-1)**(s//2)
    den = 8*at(0, 0) + 24*(at(2, 0)+at(0, 2)) + 4*(at(4, 0)+at(0, 4))
    even = 16*at(1, 0) + 9*at(3, 0) + 7*at(1, 2)
    odd = 16*at(0, 1) + 9*at(0, 3) + 7*at(2, 1)
    cross = 4*(at(4, 0)-at(0, 4)) + 10*(at(2, 0)-at(0, 2))
    return [v/2 for v in (den, even+odd, even-odd, cross)]


def step(f, rows):
    a, b, c, d = f
    return derive(a, rows), [derive(v, rows) for v in b], [derive(v, rows) for v in c], derive(d, rows)


def check():
    pure = mul(W, shift(W, 8))
    xt = [mul(t, shift(W, 8)) for t in T]
    yt = [mul(W, shift(t, 8)) for t in T]
    coupled = sumof(*(scale(e, mul(t, shift(t, 8))) for e, t in zip(EPS, T)))
    h = pure, xt, yt, coupled
    for r in range(9):
        k = h
        for s in range(9):
            a, b, c, d = k
            den, ca, cb, cc = data(r, s)
            assert contract(a, W) == scale(den, W)
            assert [contract(x, W) for x in b] == [scale(ca, t) for t in T]
            assert [contract(x, W) for x in c] == [scale(cb, t) for t in T]
            assert [scale(-e, contract(a, t)) for e, t in zip(EPS, T)] == [scale(cc, t) for t in T]
            assert contract(d, W) == scale(-2*cc, W)
            assert sumof(*(contract(x, t) for x, t in zip(b, T))) == scale(2*cb, W)
            assert sumof(*(contract(x, t) for x, t in zip(c, T))) == scale(2*ca, W)
            k = step(k, K)
        h = step(h, H)
    print("PASS. 81 mixed derivatives, 7 table equations each, all 8 axes.")


if __name__ == "__main__":
    check()
