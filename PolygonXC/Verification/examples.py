#!/usr/bin/env python3
"""Deterministic exact examples for the six block choices and the scale inequalities.

These finite tests illustrate the proof. The Lean code has no dependence on them.
"""
from fractions import Fraction as Q
from itertools import combinations
from random import Random


def check(condition, *detail):
    if not condition:
        raise ValueError(detail)


def choices(X, S):
    """Report one available centre for each of the six types in a group of ten."""
    out = {}
    for flip in range(2):
        order = list(range(10))
        if flip:
            order.reverse()
        for b, c, d in combinations(order, 3):
            h = X[b] * S[b]
            if h <= X[d] * S[c] and h <= X[c] * S[d]:
                out[3 * flip] = b
                break
        for k, (x, s) in enumerate([(X, S), (S, X)], 1):
            for a, b, c, d in combinations(order, 4):
                if x[b] <= x[d] and s[b] <= s[a] and x[b]*s[b] <= x[d]*s[c]:
                    out[3 * flip + k] = b
                    break
    check(out, X, S)
    return out


def weights(D, left, v, m):
    """Product distances to a free terminal, exact even for extreme spacings."""
    C = []
    n = len(v)
    for a, p in zip(left, v):
        ends = [f for f in (a, a + m - 1) if p != f]
        C.append([min(Q(D(q, f), D(p, f)) for f in ends) for q in v])
    w = [Q(1)] * n
    for _ in range(n-1):
        w = [min(c*b for c, b in zip(row, w)) for row in C]
    for i, row in enumerate(C):
        check(w[i] > 0 and all(w[i] <= c*b for c, b in zip(row, w)), C)
    return w

def example():
    x = [0, 1, 2, 20, 21, 22]
    slopes = (0, 1000, 1001, 1002, 3000)
    y = [0]
    for i, b in enumerate(slopes):
        y.append(y[-1] + b*(x[i+1]-x[i]))
    def d(i, j):
        return Q(y[i] - y[j] - slopes[j]*(x[i]-x[j]), 1000)
    check(d(2, 0)*d(5, 3) == Q(999, 500))
    check(d(2, 3)*d(5, 0) == Q(10359, 25000))
    check(d(2, 0)*d(5, 3) > d(2, 3)*d(5, 0))


def run():
    example()
    rng = Random(410527)
    uses = [0] * 6
    inequalities = 0
    total = 0
    for trial in range(48):
        m = rng.randrange(3, 8)
        groups = rng.randrange(4, 11)
        total += groups
        x = [0]
        y = [0]
        s = [0]
        for k in range(10*m*groups - 1):
            if trial % 4 == 0:
                a, b = rng.randrange(1, 512), rng.randrange(1, 512)
            elif trial % 4 == 1:
                a = b = 1
            elif trial % 4 == 2:
                a, b = 2**(k % (10*m)), 2**(10*m-1-k % (10*m))
            else:
                a, b = 2**rng.randrange(400), 2**rng.randrange(400)
            x.append(x[-1]+a)
            s.append(s[-1]+b)
            y.append(y[-1]+a*(s[-2]+s[-1]))

        def D(i, f):
            return y[i] - y[f] - 2*s[f]*(x[i]-x[f])

        bins = [[] for _ in range(6)]
        for g in range(groups):
            starts = range(10*m*g, 10*m*(g+1), m)
            widths = [[z[l+m-1]-z[l] for l in starts] for z in (x, s)]
            for col, b in choices(*widths).items():
                bins[col].append(starts[b])
        for col, left in enumerate(bins):
            if not left:
                continue
            for label in range(m+1):
                v = [l+(label if label < m else rng.randrange(m)) for l in left]
                w = weights(D, left, v, m)
                uses[col] += 1
                for i, a in enumerate(left):
                    for f in range(a, a+m):
                        least = w[i]*D(v[i], f)
                        for j, q in enumerate(v):
                            check(least <= w[j]*D(q, f), trial, col, i, j, f)
                            inequalities += 1
    check(min(uses) > 0)
    print("Horizontal separation counterexample verified")
    print("Groups", total)
    print("Cases per type", uses)
    print("Exact comparisons", inequalities)


if __name__ == "__main__":
    run()
