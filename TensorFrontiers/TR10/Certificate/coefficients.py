"""Independent rational verification of contributions, signs, and entries."""

import json
import sys
import time
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations
from math import prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

with open(sys.argv[1], encoding="utf8") as stream:
    X = json.load(stream)
start = time.time()
P = X["faces"]
C = X["edges"]
assert len(P) == 9215 and len(C) == 4998
assert all(
    len(t) == 4 and len(set(t)) == 4 and all(type(i) == int and 0 <= i < 1428 for i in t) for t in P
)
assert all(type(i) == int for e in C for i in e)
assert all(j is None or type(j) == int and 0 <= j < 4 for j in X["near"])
D = {}
for i, j, *e in C:
    D[i, j] = e
    D[j, i] = [-v for v in e]


def lagrange(k, x):
    a = k // 3
    i, j = [v for v in range(3 * a, 3 * a + 3) if v != k]
    num = (x - i) * (x - j)
    den = (k - i) * (k - j)
    assert num % den == 0
    return num // den


eta = [[lagrange(k, v) for v in range(1428)] for k in range(12)]


def vand(T):
    return prod(j - i for i, j in combinations(T, 2))


A = [{} for _ in range(4)]
nums = [0, 0, 0, 0]


def add(g, key, num, den):
    if not num:
        return
    nums[g] += 1
    v = A[g].get(key, 0) + Q(num, den)
    if v:
        A[g][key] = v
    else:
        A[g].pop(key, None)


M = [0] * 3
Z = [0] * 12
for t, T in enumerate(P):
    p = {v: (-1) ** l * vand(T[:l] + T[l + 1 :]) for l, v in enumerate(T)}
    den = prod(p.values())
    W = set(T) | set(range(12))
    a = dict.fromkeys(W, 0)
    b = dict.fromkeys(W, 0)
    for v in T:
        e = D.get((T[0], v), [0] * 8)
        total = sum(e[:4])
        for u in range(4):
            # Raw projected first column and twice the second column.
            x = p[v] * e[u]
            y = p[v] * (total * e[u] - e[4 + u])
            a[v] += x
            b[v] += y
            for k in range(3 * u, 3 * u + 3):
                a[k] -= eta[k][v] * x
                b[k] -= eta[k][v] * y
    for i in W:
        p.setdefault(i, 0)
    X = sorted(i for i in W if p[i] or a[i] or b[i])
    for r in range(3):
        for q in [a, b, p]:
            assert sum(q[i] * i**r for i in X) == 0
    for i, j, k in combinations_with_replacement(sorted(T), 3):
        add(0, (i, j, k), p[i] * p[j] * p[k], den)
    for i, j in combinations(X, 2):
        ap = a[i] * p[j] - a[j] * p[i]
        bp = b[i] * p[j] - b[j] * p[i]
        if not (ap or bp):
            continue
        for k in X:
            add(1, (i, j, k), ap * p[k], den)
            add(2, (i, j, k), bp * p[k] - 2 * ap * a[k], den)
    for i, j, k in combinations(X, 3):
        det = (
            p[i] * (a[j] * b[k] - a[k] * b[j])
            - p[j] * (a[i] * b[k] - a[k] * b[i])
            + p[k] * (a[i] * b[j] - a[j] * b[i])
        )
        add(3, (i, j, k), det, den)
    for h in range(3):
        val = 4 * a[h] * a[3] * a[6] - sum(
            p[i] * a[j] * b[k] for i, j, k in permutations((h, 3, 6))
        )
        M[h] += Q(val, 4 * den)
    for h in range(12):
        i, j = [u for u in range(3 * (h // 3), 3 * (h // 3) + 3) if u != h]
        Z[h] += Q(a[h] * p[i] * p[j], den)
print(
    "counts",
    nums,
    "residues",
    list(map(len, A)),
    "mixed",
    list(map(str, M)),
    "periods",
    list(map(str, Z)),
    "elapsed",
    time.time() - start,
)
assert nums == [184300, 529120, 1898362, 535151]
assert not any(A)
assert M == [Q(27, 2), -33, 21]
assert [2 * z for z in Z] == [1] * 3 + [-1] * 6 + [1] * 3
