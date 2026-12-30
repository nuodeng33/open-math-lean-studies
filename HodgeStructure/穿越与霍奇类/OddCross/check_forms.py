"""Exact signed-pattern checks. Run without optimization."""
from itertools import combinations_with_replacement, combinations, product
from math import gcd
from collections import defaultdict


def forms(n):
    if n % 5 == 0:
        q = n // 5
        return [((-3, -3, 1, 5), (1+q, 1-q, -1+2*q, -1-2*q))]
    if n == 9:
        return []
    q = n // 3
    rows = [
        ((-5, -5, 1, 9), (1+q, -1+q, 3-q, -3-q)),
        ((-2, -2, 1, 3), (1+q, -1+q, -q, -q)),
    ]
    if n == 27:
        rows.append(((1, 8, 20, 25), (9, 12, 16, 17)))
    return rows


def normalize(n, a, b):
    def word(v, k):
        return min(tuple(sorted(i*s*k % n for i in v)) for s in (1, -1))
    return min(tuple(sorted((word(a, h), word(b, h))))
               for t in set(a+b) if gcd(t, n) == 1 for h in [pow(t, -1, n)])


def verify(n):
    tests = [t for t in range(1, n//2+1) if gcd(t, n) == 1]
    words = defaultdict(lambda: defaultdict(list))
    count = 0
    for a,b,c in combinations_with_replacement(range(1,n), 3):
        d = -(a+b+c) % n
        if d < c or gcd(a,b,c,d,n) > 1:
            continue
        count += 1
        v = (a,b,c,d)
        w = tuple(sum(i*t % n for i in v)//n - 2 for t in tests)
        u = tuple(abs(i) for i in w)
        if len(set(u)) != 2:
            continue
        words[u][min(w, tuple(-i for i in w))].append(v)
    bad = set()
    for same in words.values():
        for A, B in combinations(same.values(), 2):
            for a, b in product(A, B):
                bad.add(normalize(n, a, b))
    claim = {normalize(n, a, b) for a, b in forms(n)}
    assert claim == bad, (n, bad ^ claim)
    print(f"n={n} words={count} orbits={len(bad)} {sorted(bad)}")


def cross(n):
    def distances(a):
        assert all(sum(i*t % n for i in a) == 2*n for t in (1,2))
        return [tuple(abs(n - a[0]*t % n - i*t % n) for t in (1,2)) for i in a[1:]]
    for a,b in forms(n):
        x = distances(a)[0]
        y = distances(b)
        assert all(x[0]*w != x[1]*v for v,w in y+[(n,n)])
        print(f"n={n} first={x} second={y}")


if __name__ == "__main__":
    assert __debug__
    for n in (9, 25, 27, 81, 125):
        verify(n)
        cross(n)
