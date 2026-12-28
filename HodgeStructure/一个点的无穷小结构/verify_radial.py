"""Exact checks of the radial example, colength formula and interpolating targets.

Python 3.10+ with the standard library. Commands: python -B verify_radial.py
"""
from fractions import Fraction as Q
from math import comb, prod
from itertools import combinations, product
from functools import lru_cache


def first_level(n, r):
    assert r >= 2 and n >= 2
    t = 1
    while comb(t+r-1, r-1) < n:
        t += 1
    return t


def binomial_split(n, level):
    """Macaulay expansion from the highest lower index down."""
    pieces = []
    for j in range(level, 0, -1):
        if not n:
            break
        lo, hi = j, j+1
        while comb(hi, j) <= n:
            hi *= 2
        while hi > lo+1:
            mid = (lo+hi)//2
            if comb(mid, j) <= n:
                lo = mid
            else:
                hi = mid
        n -= comb(lo, j)
        pieces.append((lo, j))
    assert n == 0 and all(a[0] > b[0] for a, b in zip(pieces, pieces[1:]))
    return pieces


def a_formula(n, r):
    t = first_level(n, r)
    more = binomial_split(n-comb(t+r-2, r-1), t)
    first = comb(t+r-1, r)+sum(comb(b+1, j) for b, j in more)
    tail = binomial_split(comb(t+r-1, r-1)-n, r-2)
    second = comb(t+r, r)-sum(comb(b+1, j+1) for b, j in tail)
    assert first == second
    return first


@lru_cache(None)
def layer(r, t):
    if r == 1:
        return [(t,)]
    return [(i, *rest) for i in range(t+1) for rest in layer(r-1, t-i)]


def staircase(n, r):
    t = first_level(n, r)
    low = {m for i in range(t) for m in layer(r, i)}
    cols = {q[:-1]: q[-1] for q in sorted(low)}
    for q in layer(r, t):
        low.add(q)
        cols[q[:-1]] = q[-1]
        if len(cols) == n:
            break
    assert len(low) == a_formula(n, r)
    assert len(cols) == n
    for a, h in cols.items():
        for i, s in enumerate(a):
            if s:
                b = list(a)
                b[i] -= 1
                assert cols[tuple(b)] > h
    return cols


def corners_minima(r, max_length):
    """Independent BFS over *all* finite labelled downsets of small size."""
    start = (0,)*r
    def pred(a):
        for i in range(r):
            if a[i]:
                yield a[:i]+(a[i]-1,)+a[i+1:]
    def succ(a):
        for i in range(r):
            yield a[:i]+(a[i]+1,)+a[i+1:]
    states = {frozenset([start])}
    count = 0
    observed = {}
    for length in range(1, max_length+1):
        nxt = set()
        for shape in states:
            count += 1
            corners = [s for s in shape if shape.isdisjoint(succ(s))]
            z = len(corners)
            observed.setdefault(z, length)
            if length == max_length:
                continue
            for a in shape:
                for u in succ(a):
                    if u not in shape and all(p in shape for p in pred(u)):
                        nxt.add(shape | {u})
        states = nxt
    for n in range(2, max_length+1):
        if a_formula(n, r) <= max_length:
            assert observed[n] == a_formula(n, r)
        else:
            assert n not in observed
    print(f"r={r}: {count} labelled downsets through size {max_length}, minima {observed}")


def rank_rational(matrix):
    pivots = {}
    for row in matrix:
        a = {i: Q(x) for i, x in enumerate(row) if x}
        while a:
            i = min(a)
            c = a[i]
            if i not in pivots:
                pivots[i] = {k: v/c for k, v in a.items()}
                break
            for j, v in pivots[i].items():
                u = a.get(j, 0) - c*v
                if u:
                    a[j] = u
                else:
                    a.pop(j, None)
    return len(pivots)


def check_construct(n, r, signs):
    """Rank the whole pairing in the ordinary monomial basis, independently of the flag."""
    cols = staircase(n, r)
    level = first_level(n, r)
    D = {a: sum(a)+h for a, h in cols.items()}
    sig = dict(zip(sorted(cols), signs, strict=True))
    pts = [(*a, 1) for a in sorted(cols)]
    rows = [m for j in range(2*level+1) for m in layer(r, j)]

    @lru_cache(None)
    def ell(m):
        d = sum(m)
        if d % 2 or d < 2*min(D.values()):
            return 0
        return sum(sig[p[:-1]]*prod(v**e for v, e in zip(p, m))
                   for p in pts if 2*D[p[:-1]] == d)

    pairing = ([ell(tuple(i+j for i, j in zip(a, b))) for a in rows] for b in rows)
    actual = rank_rational(pairing)
    expected = 2*a_formula(n, r)-n
    assert actual == expected
    def at(a, b):
        return prod(b[i]-h for i, v in enumerate(a) for h in range(v))
    for d in set(D.values()):
        group = sorted(a for a in cols if D[a] == d)
        data = [[at(a, b) for b in group] for a in group]
        assert rank_rational(data) == len(group)
    for a, b in product(cols, repeat=2):
        assert not at(a, b) or D[b] <= D[a]
    print(f"n={n} r={r}: full moment matrix rank {actual}, block interpolation verified")


def radial_value(n, signs, x):
    R = sum(t*t for t in x)
    total = sum((t*R)**2 for t in x)
    comp = total
    for i, j in combinations(range(n), 2):
        a, b, c, d = x[i], x[j], signs[i], signs[j]
        total += (c*a*a-d*b*b)**2 + 2*(n-1+c*d)*(a*b)**2
        comp += a**4+b**4+2*(n-1)*(a*b)**2
    assert total == comp == R**3+(n-1)*R**2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not run with -O")
    for n in range(3, 11):
        for s in product((-1, 1), repeat=n):
            radial_value(n, s, list(range(-2, n-2)))
    for r in range(2, 11):
        for n in range(2, 110):
            size = 2*a_formula(n, r)-n
            assert n+2 <= size <= n*n
            assert (r != 2 or size == n*n) and (r < n or size == n+2)
            if n <= 32:
                staircase(n, r)
    for r, bound in [(2, 18), (3, 13), (4, 10)]:
        corners_minima(r, bound)
    for n, r in [(3, 2), (4, 3), (5, 2), (5, 3), (6, 3), (7, 3), (8, 4), (10, 3), (5, 5)]:
        check_construct(n, r, [(-1)**j for j in range(n)])
    for n in [3, 4, 5, 6, 7, 8, 10, 12, 20, 64, 100]:
        print("n =", n, ", r = 2,3,4,5,6,n:", [2*a_formula(n, r)-n for r in (2,3,4,5,6,n)])
    print("PASS: two calculations, finite lower-set enumeration, and exact rational ranks")
