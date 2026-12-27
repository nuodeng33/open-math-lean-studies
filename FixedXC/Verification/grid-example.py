#!/usr/bin/env python3
"""Integer checks for the reflection and visibility arguments in GridSeparation.

These are supplementary finite examples. The Lean proof covers all sizes.
"""
from itertools import product
from math import ceil, log2


def check(h):
    if not h:
        raise ArithmeticError("grid invariant failed")


def samples(n):
    if n <= 2:
        return [[1, 0], [0, 1]][:n]
    h = n - 1
    sub = samples((n + 1) // 2)
    return [sub[min(i, h - i)] + [max(2*i - h, 0), max(h - 2*i, 0)]
            for i in range(n)]


def encode(n, a, b, c):
    if n <= 2:
        return [a, a + b + c] if n == 2 else [a, 0]
    h = n - 1
    slope = b + c*h
    if slope < 0:
        a, b = a + b*h + c*h*h, -b - 2*c*h
    return encode((n + 1)//2, a, b, c) + [max(0, slope), max(0, -slope)]


def dot(u, v):
    check(len(u) == len(v))
    return sum(a*b for a, b in zip(u, v))


def test_folds():
    count = 0
    for n in (2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64):
        matrix = samples(n)
        check(all(len(v) == 2*ceil(log2(n)) and min(v) >= 0 for v in matrix))
        for b, c, d in product(range(-3, 4), repeat=3):
            x = [b*i + d*i*i for i in range(n)]
            y = [c*i + d*i*i for i in range(n)]
            a = -min(x) - min(y)
            alpha = encode(n, -min(x), b, d)
            beta = encode(n, a + min(x), c, d)
            check(min(alpha+beta) >= 0)
            for i in range(n):
                check(dot(matrix[i], alpha) == x[i] - min(x))
                check(dot(matrix[i], beta) == a + min(x) + y[i])
            for i, j in ((0, n-1), (n//2, 1), (x.index(min(x)), y.index(min(y)))):
                check(dot(matrix[i]+matrix[j], alpha+beta) == a+x[i]+y[j])
            count += 1
    print("Exact two-coordinate quadratic decompositions:", count)


def test_visibility():
    count = total = 0
    for n in (7, 13, 17, 25):
        grid = list(product(range(n), repeat=2))
        for modulus in (1, 3, 5):
            s = {(x, y) for x, y in grid if modulus == 1 or (x*y+2*x+y) % modulus}
            rows = {y: sorted(x for x, v in s if v == y) for y in range(n)}
            cols = {x: sorted(y for u, y in s if u == x) for x in range(n)}
            for a, b in sorted(s):
                hidden = 0
                for x, y in s:
                    z = next((u for u in rows[y] if (u-x)*(u-a) < 0), None)
                    t = next((v for v in cols[x] if (v-y)*(v-b) < 0), None)
                    if z is None or t is None:
                        continue
                    extra = (a-x)*(a-z) + (b-y)*(b-t)
                    check(extra > 0 and (z-x)*(t-y)*extra != 0)
                    check(a*a + b*b == x*x + y*y + (a-x)*(z+x) + (b-y)*(t+y) + extra)
                    hidden += 1
                check(len(s) - hidden <= 6*n)
                count += 1
                total += hidden
    print("Endpoint counts:", count, "strict interior witness identities:", total)


if __name__ == "__main__":
    test_folds()
    test_visibility()
    for k in (2, 5, 10, 20):
        n = 2**k
        print(f"N={n}, vertices={n*n}, charts>={(n+11)//12}, xc in [{2*k},{4*k}]")
