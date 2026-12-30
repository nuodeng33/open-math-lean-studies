"""Deterministic integer checks, no dependencies beyond the Python standard library."""
from itertools import combinations, combinations_with_replacement, product
from collections import defaultdict
from fractions import Fraction
from math import gcd


def row_high(n):
    h = n//2
    return ((-3, 1, -6, 8), (h-3, h+1, h-2, h+4))


LOW = (((1, 2, 8, 21), (4, 5, 6, 17)), ((1, 2, 10, 19), (3, 4, 8, 17)))


def residues(v, n, a=1):
    return tuple(sorted(i*a % n for i in v))


def canonical(n, e, f):
    return min(tuple(sorted((residues(e, n, a), residues(f, n, a*r))))
               for a in range(1, n, 2) for r in (1, -1))


def pair(n, e, f, j, k, split):
    active = (j, k)
    for v in (e, f):
        assert all(sum(a*t % n for a in v) == 2*n for t in active)
        assert all((a+b) % n != 0 for a, b in combinations(v, 2))

    def column(v, h):
        return tuple(abs(n - v[0]*t % n - v[h]*t % n) for t in active)

    x = column(e, split)
    y = [column(f, i) for i in (1, 2, 3)] + [(n, n)]
    assert all(x[0]*w != x[1]*v for v, w in y)
    print(f"period n={n} tests={active} first={x} second={y}")


def rows(n, restricted):
    h = n//2
    if restricted:
        for a,b in combinations(range(1,n,2),2):
            if (a+b) % h == 0 or (a-b) % h == 0:
                continue
            for c in range(1,h):
                d = (-(a+b)//2-c) % h
                if d >= c:
                    yield (a,b,2*c,2*d)
    else:
        for a,b,c in combinations_with_replacement(range(1,n),3):
            d = -(a+b+c) % n
            if d >= c:
                yield (a,b,c,d)


def check(n, restricted):
    tests = range(1,n//2,2)

    def signed(v):
        s = tuple(sum(t*i % n for i in v)//n-2 for t in tests)
        return min(s, tuple(-t for t in s))

    def shifts(v):
        candidates = {signed(v)}
        d = gcd(*v, n)
        m = n//d
        x = sorted(i//d for i in v)
        for i in set(x):
            r = x.copy()
            r.remove(i)
            if i not in r:
                continue
            r.remove(i)
            b,c = r
            j = (m//2-i-b) % m
            assert j
            candidates.add(signed((d*j,d*j,d*b,-d*c)))
        if len(set(x)) == 4 and any((a+b) % m == m//2 for a,b in combinations(x, 2)):
            a = next(i for i in x if i % 2)
            x.remove(a)
            x.remove((m//2-a) % m)
            for b in x:
                e = ((b-a) % m, (b-a) % m, 2*a % m, -2*b % m)
                assert 0 not in e
                candidates.update(shifts(tuple(t*d for t in e)))
        assert {tuple(abs(i) for i in u) for u in candidates} == \
               {tuple(abs(i) for i in signed(v))}
        return candidates

    groups = defaultdict(lambda: defaultdict(list))
    count = 0
    for e in rows(n, restricted):
        count += 1
        z = signed(e)
        a = tuple(abs(i) for i in z)
        if len(set(a)) == 2:
            groups[a][z].append(e)
    bad = set()
    conflicts = 0
    for signatures in groups.values():
        for X,Y in combinations(signatures.values(),2):
            for e,f in product(X,Y):
                if not restricted and shifts(e) & shifts(f):
                    continue
                conflicts += 1
                bad.add(canonical(n, e, f))
    expected = set()
    h = n
    while h >= 32:
        for e, f in (LOW if h == 32 else [row_high(h)]):
            d = n//h
            expected.add(canonical(n, [d*i for i in e], [d*i for i in f]))
        if restricted:
            break
        h //= 2
    assert bad == expected, bad ^ expected
    print(f"n={n} restricted={restricted} words={count} pairs={conflicts} orbits={sorted(bad)}")


def geometry():
    count = 0
    for c,s,x in product(range(-4,5), repeat=3):
        if not c or not s or c*x == 1 or (c*s)**2 == 1:
            continue
        def T(u):
            return Fraction((u+x)*(1-c*u), 2*u*(1-c*x))
        t = T(s)
        assert T(-s) == 1-t
        assert 4*s*s*t*(1-t)*(1-c*x)**2 == (s*s-x*x)*(1-c*c*s*s)
        y = 2*s*t
        assert (y-s*(1-c*s))/(1-c*s+c*y) == x
        count += 1
    print("coordinate samples", count)


if __name__ == "__main__":
    assert __debug__
    geometry()
    pair(32, *LOW[0], 3, 7, 1)
    pair(32, *LOW[1], 3, 5, 1)
    for n in (64, 128, 256, 512):
        pair(n, *row_high(n), 1, 3, 2)
    for n in (8,16,32,64,128):
        check(n, True)
        check(n, False)
