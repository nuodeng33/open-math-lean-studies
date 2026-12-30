"""W610 via a single W611, including every signed line, cut and exterior mask."""
import sys
from itertools import combinations, product
from pathlib import Path
from fractions import Fraction as F

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "SpinGain"))
from sg_exterior import (
    EPS, ONE, P, ax, degree, fm, letters, lower, mul, parity, prod, reflection,
    scale, sumof,
)

if not __debug__:
    raise RuntimeError("Run without -O.")


def add(*v):
    return tuple(map(sum, zip(*v)))


def neg(v):
    return tuple(-s for s in v)


x, y, z, w = [tuple(int(i == k) for k in range(4)) for i in range(4)]
a, b, c, d = [tuple(F(s, 2) for s in t) for t in
              [(1, -1, -1, 1), (1, -1, 1, -1), (1, 1, 1, 1), (1, 1, -1, -1)]]
h1, h2, h3, h4 = add(w, b), add(a, neg(w)), add(x, neg(b)), add(x, neg(a))
pairs = [([], [x, w, a, b]), ([], [y, z, c, d]), ([h1], [x, a]), ([h2], [x, b]),
         ([h3], [w, a]), ([h4], [w, b]), ([h1, h4], []), ([h2, h3], [])]
edges = ([(6, 2), (6, 5), (3, 7), (4, 7)]
         + [(i, j) for i in (2, 5) for j in (0, 1)]
         + [(j, i) for i in (3, 4) for j in (0, 1)])


def det(u, v):
    return u[0]*v[1] - u[1]*v[0]


def internal(v):
    return v[2]+v[3], v[0]+v[1]


def check_lines():
    counts = []
    for fixed, free in pairs:
        H = [internal(v) for v in fixed]
        W = [internal(v) for v in free]
        ds = []
        for signs in product([1, -1], repeat=len(W)):
            total = F(0)
            for J in combinations(range(len(W)), 2-len(H)):
                q = det(*(H+[W[j] for j in J]))**2
                for j in J:
                    q *= signs[j]
                total += q
            assert total != 0
            ds.append(abs(total))
        counts.append(len(ds))
    assert sum(counts) == 50


# Variable order for the two shears is (z,x,w,y) in the original x,y,z,w.
u = [letters(i) for i in (4, 12, 0, 8)]


def point(v):
    return prod(*(sumof(*(scale(q, row[j]) for q, row in zip(v, u)))
                  for j in range(4)))


def vertex(fixed, free):
    t = prod(*(point(v) for v in fixed), *(ax(ONE, -8, point(v)) for v in free))
    out = {}
    for m, value in t.items():
        out = ax(out, value, fm({m & 255: 1}, {m >> 8: 1}))
    return scale((F(1, 2), -4, 32)[len(fixed)], out)


def dot(t, q):
    return sum(z*t.get(j, 0) for j, z in q.items())


def rotate(y):
    # The matrix on columns of one-form coefficients is G = 2 I + P7 P8.
    def cols(P):
        r = [{} for _ in range(16)]
        for m, v in P.items():
            a = m & -m
            r[(m-a).bit_length()-1][a] = v
            r[a.bit_length()-1][m-a] = -v
        return r

    U, V = cols(P[6]), cols(P[7])

    def act(row, S):
        return sumof(*(scale(c, S[j.bit_length()-1]) for j, c in row.items()))

    R = [ax({1 << i: 2}, 1, act(V[i], U)) for i in range(16)]
    return sumof(*(scale(q, prod(*(R[j] for j in range(16) if m >> j & 1)))
                   for m, q in y.items()))


def auxiliary():
    check_lines()
    parts = [vertex(*pair) for pair in pairs]
    r = [s[0]/32 for s in parts]
    d7, d8 = [[dot(t, q)/128 for t in parts] for q in P[6:]]
    assert r == [1, 21, 1, 1, 1, 1, 1, 1]
    assert d7 == [2, -6, 1, 1, 1, 1, 0, 0]
    assert d8 == [0, 0, -1, 1, 1, -1, -2, 2]
    delta = [a+7*b for a, b in zip(d7, d8)]
    cuts = [S for S in range(1, 255)
            if all(not (S >> a & 1) or S >> b & 1 for a, b in edges)]
    assert not sum(delta)
    assert min(sum(z for i, z in enumerate(delta) if S >> i & 1) for S in cuts) > 0
    C = sumof(*parts)
    assert C[0] == C[65535] == 896 and C == parity(C, 0) and reflection(C) == C
    assert all(lower(q, C) == scale(-s, mul(q, C)) for q, s in zip(P, EPS))
    assert [sum(v*v for v in degree(C, j).values()) for j in range(0, 17, 4)] == [
        802816, 1835008, 2326528, 1835008, 802816]
    assert rotate(C) == {m: c*5**(m.bit_count()//2) for m, c in C.items()}
    assert rotate(ax(P[6], 7, P[7])) == scale(25, ax(P[7], -1, P[6]))
    assert all(rotate(q) == scale(5, q) for q in P[:6])
    return scale(F(1, 896), C)


if __name__ == "__main__":
    auxiliary()
    print("99 PASS. 50 signed lines, all cuts, full auxiliary table and matched rotation.")
