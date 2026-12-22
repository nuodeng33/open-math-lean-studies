"""Characteristic-zero rank witnesses by specialization modulo 1009.

All coefficients of univariate polynomials are ascending.
"""

from functools import lru_cache
from math import comb

from inverse_jet import (
    P,
    X,
    at,
    data,
    diff,
    dot,
    interp,
    inv,
    inverse,
    jets,
    lin,
    mul,
    newpoint,
    plus,
    rank,
    scale,
    transpose,
)
from prefix_56 import inter, ith, p, paths

if not __debug__:
    raise RuntimeError("enable assertions")
assert p == P
interpolation = lru_cache(maxsize=None)(interp)


def powers(k):
    return [(i, j) for i in range(k + 1) for j in range(k + 1 - i)]


def coeffs(z, R, dir, m=4):
    p = [z, at(R, dir)]
    for i in range(2, m + 1):
        r = 11 * (i - 1)
        v = [
            data(lin([pow(k, j, P) for j in range(i)], p))[0][:-2] for k in range(r + 1)
        ]
        p.append(scale(-1, at(R, lin(interpolation(r)[i], v))))
    return p


def mac(bases, m):
    M = []
    cols = powers(m)
    for co, k in bases:
        for i, j in powers(m - k):
            row = [0] * len(cols)
            for (l, h), v in zip(powers(k), co, strict=True):
                row[cols.index((i + l, j + h))] = v
            M.append(row)
    assert (len(M), len(cols)) == (31, 28)
    assert rank(M) == 26
    print("Macaulay coefficient rank", rank(M), "of", len(cols))


def inverse_test(n):
    z = newpoint(n, 1)
    _, _, H, _, V, _, _, D = data(z)
    R = inverse(transpose([jets(z, X(i))[0] for i in range(n)]))
    du = R[2]
    print(n, [du[i] for i in (3, 5, 6, 8)])
    a = diff(X(6), scale(du[6] * inv(du[3]), X(3)))
    b = diff(X(5), scale(du[5] * inv(du[3]), X(3)))
    m = 4
    vals = [coeffs(z, R, plus(H, scale(i, a), scale(j, b)), m) for i, j in powers(m)]
    bases = []
    for k in range(2, m + 1):
        B = inverse(
            [
                [pow(i, l, P) * pow(j, h, P) % P for l, h in powers(m)]
                for i, j in powers(m)
            ]
        )
        v = at(B, [q[k][2] for q in vals])
        terms = dict(zip(powers(m), v))
        co = [terms[x] for x in powers(k)]
        print(k, co)
        assert all(t == 0 for x, t in terms.items() if sum(x) > k or sum(x) == 0)
        bases.append((co, k))
    mac(bases, 6)
    assert all(du[i] == 0 for i in (0, 1, 2, 4)) and du[3]
    assert dot(du, H) == 0
    if n == 55:

        def annihilator(basis):
            return [[dot(row, mul(v, f)) for f in basis] for v in V for row in R[:8]]

        assert rank(annihilator([X(0), D])) == 0
        assert rank(annihilator([X(i) for i in range(25)])) == 23
        print("multiplier rank on degrees 0 through 24 is 23, unit and D killed")


def center(v, b):
    n = len(v) - 1
    return [
        sum(int(v[j]) * comb(j, i) * pow(b, j - i, p) for j in range(i, n + 1)) % p
        for i in range(n + 1)
    ]


def mon(v):
    assert v[-1]
    return [int(j) * pow(int(v[-1]), -1, p) % p for j in v]


def triple(v):
    return v[-3], v[-4], (v[-6] - v[-3] * v[-4]) % p


def sieve():
    table = paths()
    assert len(table) == 32
    slopes = {}
    defects = {}
    survivors = []
    for i, path in table.items():
        W, _, Y = ith(path, 42, 271)
        f = mon(inter @ Y.val % p)
        b = -f[55] * pow(56, -1, p) % p
        f = center(f, b)
        g = center(mon((inter @ W[4].val % p)[:5]), b)
        assert f[-2] == 0
        if g[-2]:
            slopes[i] = g[-2]
            continue
        assert path[2][-1] == 8
        H = center(mon((inter @ W[8].val % p)[:9]), b)
        assert not H[-2]
        a, c, d = [(j - 5 * k) % p for j, k in zip(triple(f), triple(H), strict=True)]
        det = (4 * d + a * c) % p
        if det:
            defects[i] = det
        else:
            survivors.append(i)
            last = path[-1]
            assert last[0] + last[1] == 56
            assert last[1] <= 24 and ((last[1] == 12) == (i == 39))
    print("quartic", slopes)
    print("head defect", defects)
    print("remaining", survivors)
    assert survivors == [35, 36, 38, 39, 40, 41, 42]


if __name__ == "__main__":
    inverse_test(43)
    inverse_test(55)
    sieve()
    print("PASS")
