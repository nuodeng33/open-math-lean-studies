"""Independent rational identity checks for pure-powers-IV through VI.
The matrices below are abstract cohomology tests, not varieties produced.
"""
from fractions import Fraction as F
from math import comb
from itertools import product


def rank(a):
    m = [[F(t) for t in row] for row in a]
    n = len(m)
    for j in range(n):
        k = next((k for k in range(j, n) if m[k][j]), None)
        if k is None:
            return j
        m[k], m[j] = m[j], m[k]
        m[j] = [t / m[j][j] for t in m[j]]
        for k in range(j + 1, n):
            if m[k][j]:
                m[k] = [v - m[k][j] * u for v, u in zip(m[k], m[j])]
    return n


def coefficient(h, factors):
    # Reverse, integer dynamic programming in the truncated ring.
    t = {tuple(h): 1}
    for g in factors:
        out = {}
        for e, a in t.items():
            for j, v in enumerate(g):
                if e[j] and v:
                    w = list(e)
                    w[j] -= 1
                    w = tuple(w)
                    out[w] = out.get(w, 0) + a * v
        t = out
    return t.get((0,) * len(h), 0)


def check(r, n):
    groups = [g for g in product(range(n + 1), repeat=r - 1) if sum(g) <= n]
    a = max(n, 2*n if r == 1 else n)
    h = [a] * r
    h[-1] += max(0, n * len(groups) - sum(h))
    sizes = [n] * len(groups)
    sizes[0] += sum(h) - sum(sizes)
    lines = [tuple(100 + t for t in g + (0,)) for g in groups]
    for p in range(1, n + 1):
        ids = [j for j, g in enumerate(groups) if sum(g) <= p]
        tab = []
        for i in ids:
            row = []
            for j in ids:
                factors = [lines[i]] * p
                for t, form in enumerate(lines):
                    factors.extend([form] * (sizes[t] - (p if j == t else 0)))
                row.append(coefficient(h, factors))
            tab.append(row)
        assert rank(tab) == comb(r + p - 1, p)
        print("response", r, n, p, "rank", len(ids))


def chcheck():
    # Compare c_R by direct binomial expansion to the truncated reciprocal.
    cnt = 0
    for R in range(1, 18):
        for t in range(1, R + 1):
            for s in range(0, R - t + 1):
                a = sum((-1)**j * comb(t + j - 1, j) * comb(j, s)
                        * comb(R, R - t - j) for j in range(s, R - t + 1))
                b = (-1)**s * comb(t + s - 1, s)
                assert a == b
                cnt += 1
    print("top Chern identities", cnt)


if __name__ == "__main__":
    assert __debug__
    chcheck()
    for r, n in [(1, 5), (2, 6), (3, 3), (4, 2)]:
        check(r, n)