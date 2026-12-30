"""The two extremal components needed to complete the ninth scalar."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "SpinGain"))
from sg_exterior import (
    EPS, F, VIN, WIN, X, Y, ax, clean, letters, lin, lower, mul, parity, prod as wedge,
    q, scale, shift, sumof,
)
from collections import defaultdict


def normalize(a):
    return {k: F(v, 2**(k.bit_count()//2)) for k, v in a.items()}


def derive(value, rows):
    out = defaultdict(int)
    for m, c in value.items():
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
    return clean(out)


def square(value):
    return derive(derive(value, boost), boost)


def dot(a, b):
    return sum(x*b.get(k, 0) for k, x in a.items())


def cross(i, j, k):
    a, b = letters(4*i), letters(4*j)
    return ax(q(lin(a, b))[k], -1, sumof(q(a)[k], q(b)[k]))


def kappa(a, k):
    p = ax(cross(0, 3, k), -1, cross(1, 2, k))
    return ax(mul(p, a), EPS[k], lower(p, a))


def check():
    a, b, z, w = [letters(4*i) for i in range(4)]
    v = normalize(WIN)
    h = [normalize(x) for x in VIN]
    A = mul(v, shift(v, 8))
    C = sumof(*(scale(e, mul(t, shift(t, 8))) for e, t in zip(EPS, h)))
    corr = scale(F(1, 8), sumof(*(wedge(*lin(a, w, s), *lin(b, z, -s)) for s in (1, -1))))
    q1 = square(A)
    q2 = square(q1)
    top = scale(F(1, 64*48), ax(q2, -16, q1))
    assert square(top) == scale(64, top)
    assert dot(top, top) == F(1, 2)
    assert corr == scale(4, top)
    for k in range(6):
        residual = kappa(ax(A, -1, C), k)
        assert dot(residual, residual) == 64
        assert not ax(residual, 1, kappa(corr, k))
    print("S91 PASS. Six normalized squared residuals 64, all vanish after adding 4 A_8.")


boost = (4, -3, -2, 1)
if __name__ == "__main__":
    check()
