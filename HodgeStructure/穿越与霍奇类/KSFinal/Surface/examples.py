"""Independent finite checks for the two component formulas in README.md."""
from collections import Counter
from itertools import product
from math import gcd


def hodge(m, s):
    return (all(0 < x < m for x in s) and sum(s) % m == 0 and
            all(2 * sum((v*x) % m for x in s) == m*len(s)
                for v in range(1, m, 2)))


def coordinates(a):
    m = 4 << a
    q = {m//2: None}
    for e in range(a+1):
        for j in range(1 << e):
            u = (pow(5, j, m) << (a-e)) % m
            assert gcd(u, m) == 1 << (a-e)
            for sign in [1, -1]:
                v = sign*u % m
                assert v not in q
                q[v] = (e, j, sign)
    assert len(q) == m-1
    return q


def flux(a, q, s):
    c = Counter()
    for x in s:
        if q[x] is not None:
            e, j, sign = q[x]
            c[e, j] -= sign
    f = {}
    for e in range(a+1):
        for j in range(1 << e):
            u = f[e-1, j % (1 << (e-1))] if e else 0
            f[e, j] = u + c[e, j]
            if e == a:
                assert f[e, j] == 0
    return {i: v for i, v in f.items() if v}


def verify_quartets(a):
    m = 4 << a
    q = coordinates(a)
    hits = Counter()
    for x in range(1, m):
        for y in range(x, m):
            for z in range(y, m):
                w = (-x-y-z) % m
                s = (x, y, z, w)
                if w < z or not hodge(m, s):
                    continue
                f = flux(a, q, s)
                hits[len(f)] += 1
                assert len(f) <= 2
                assert all(abs(v) == 1 for v in f.values())
                if len(f) == 2:
                    (e, i), (r, j) = sorted(f)
                    assert e+1 == r and j % (1 << e) == i
                    assert f[e, i] == f[r, j]
    print("degree", m, "surfaces by support", sorted(hits.items()))


def cell(a, e):
    m = 4 << a
    x = 1 << (a-e-1)
    return [x, x+m//2, m-2*x, m//2]


def fuse(a, e):
    m = 4 << a
    x = 1 << (a-e-1)
    s = cell(a, e)+cell(a, e+1)
    for v in [x, m-x, m//2, m//2]:
        s.remove(v)
    return s


def verify_orbits(a, q, left):
    m = 4 << a
    k = len(left)
    records = []
    for s in left:
        orbit = {tuple(v*x % m for x in s) for v in range(1, m, 2)}
        hist = Counter(tuple(sorted(flux(a, q, u).items())) for u in orbit)
        assert set(hist.values()) == {2}
        records.append(hist)
    costs = Counter()
    for keys in product(*records):
        path = [p for key in keys for p in key]
        assert [i[0] for i, value in path] == list(range(a))
        last, current = 0, 1
        for ((e, j), v), ((f, l), w) in zip(path, path[1:]):
            connected = v == w and j == l % (1 << e)
            last, current = current, max(current, last+1) if connected else current+1
        costs[current] += 2**k
    assert costs[k-1] == 2**(3*k-2)
    assert sum(costs.values()) == 2**(k*k+k-1)
    assert set(costs) == {k-1, k}
    print("k", k, "ordered lines by cost", sorted(costs.items()))


def verify_chain(k):
    a = 2*k-2
    m = 4 << a
    q = coordinates(a)
    left = [cell(a, 0)] + [fuse(a, e) for e in range(1, a-1, 2)] + [cell(a, a-1)]
    right = [fuse(a, e) for e in range(0, a, 2)]
    assert len(left) == k and len(right) == k-1
    assert all(len(s) == 4 and hodge(m, s) for s in left+right)
    all_nodes = {(e, 0): 1 for e in range(a)}
    assert flux(a, q, sum(left, [])) == all_nodes == flux(a, q, sum(right, []))
    if k <= 4:
        verify_orbits(a, q, left)
    values = [flux(a, q, s) for s in left]
    # Direct independent-set enumeration on the chain.
    masks = [w for w in product([0, 1], repeat=a)
             if all(u+v <= 1 for u, v in zip(w, w[1:]))]
    for n in product(range(3), repeat=k):
        f = [sum(x*t.get((e, 0), 0) for x, t in zip(n, values)) for e in range(a)]
        cost = max(sum(x*y for x, y in zip(f, w)) for w in masks)
        assert cost == sum(n)-min(n)
    print("k", k, "degree", m, "source", left, "repacked", right, "weight cases", 3**k)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for a in range(6):
        verify_quartets(a)
    for k in range(2, 7):
        verify_chain(k)
