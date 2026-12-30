"""Exact finite checks. Uses only Python standard-library integer arithmetic."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def cell(a, v, sign=1):
    e, j = v
    m = 4 << a
    x = sign * pow(5, j, m) * (1 << (a-e-1))
    return [u % m for u in (x, x+m//2, -2*x, m//2)]


def fused(a, x, y):
    m = 4 << a
    f = Counter(cell(a, x) + cell(a, y))
    for b in list(f):
        c = (-b) % m
        n = f[b]//2 if b == c else min(f[b], f[c])
        f[b] -= n
        f[c] -= n
    return sorted(f.elements())


def branch(k):
    return [(e, 0) for e in reversed(range(k))]+[(e, 1) for e in range(1, k-1)]


def words(a, k):
    p = branch(k)
    return [cell(a, p[0])] + [fused(a, p[i], p[i+1]) for i in range(1, len(p)-1, 2)] + [
        cell(a, p[-1]), cell(a, (k-1, 1), -1)]


def index(a):
    m = 4 << a
    idx = {m//2: None}
    for e in range(a+1):
        for j in range(1 << e):
            for s in (-1, 1):
                i = (s * pow(5, j, m) * (1 << (a-e))) % m
                assert i not in idx
                idx[i] = e, j, s
    return idx


def signal(a, idx, word):
    d = Counter()
    for x in word:
        q = idx[x]
        if q:
            e, j, s = q
            d[e, j] -= s
    for e in range(1, a+1):
        for j in range(1 << e):
            d[e, j] += d[e-1, j % (1 << (e-1))]
            if e == a:
                assert not d[e, j]
    return {v: n for v, n in d.items() if n}


def cost(a, f):
    # Maximum-weight independent set on the equal-sign forest.
    best = {}
    for e in reversed(range(a)):
        for j in range(1 << e):
            x = f.get((e, j), 0)
            take, omit = abs(x), 0
            if e+1 < a:
                for v in ((e+1, j), (e+1, j+(1 << e))):
                    b, z = best[v]
                    take += z if x*f.get(v, 0) > 0 else b
                    omit += b
            best[e, j] = max(take, omit), omit
    return best[0, 0][0]


def test(k, j):
    p = branch(k)
    t = {v: int(e % 2 == int(e >= 2*j)) for e, v in enumerate(p)}
    t[k-1, 1] = -1
    return t


def pairing(f, t):
    return sum(x*t.get(v, 0) for v, x in f.items())


def check_forms(k):
    a = k
    m = 4 << a
    bodies = words(a, k)
    idx = index(a)
    masks = [test(k, j) for j in range(k)]
    for n, word in enumerate(bodies):
        assert len(word) == 4
        f = signal(a, idx, word)
        assert all(sum(x*u % m for x in word) == 2*m for u in range(1, m, 2))
        assert all(pairing(f, t) == int(j != n) for j, t in enumerate(masks))
    for mask in range(1, 1 << k):
        row = [int(not (mask >> j & 1)) for j in range(k)]
        S = sum([(1+z)*w for z, w in zip(row, bodies)], [])+(k-sum(row))*bodies[-1]
        assert len(S) == 8*k and 1 in S
        f = signal(a, idx, S)
        assert cost(a, f) == 2*k-1
        assert [2*k-1-pairing(f, t) for t in masks] == row
    print("rows", (1 << k)-1, "degree", m, "length", 8*k, "cost", 2*k-1)


def markers(k):
    path = set(branch(k))
    return {(e+1, l) for e, j in path if e+1 < k for l in (j, j+(1 << e))
            if (e+1, l) not in path}


def check_markers(k):
    path = set(branch(k))
    extras = markers(k)
    assert len(extras) == 2*k-3 and (k-1, 1) in extras
    core = {x: 1 for x in path} | {x: -1 for x in extras}
    b = 3*k-4
    for j in range(k):
        t = test(k, j) | {x: -1 for x in extras}
        assert pairing(core, t) == b
        for (e, i), v in t.items():
            if e:
                assert abs(v+t.get((e-1, i % (1 << (e-1))), 0)) <= 1
    if k <= 8:
        m = 4 << k
        f = words(k, k)[:-1] + [cell(k, i, -1) for i in extras]
        assert signal(k, index(k), sum(f, [])) == core
        assert cost(k, core) == b
        for s in f:
            assert len(s) == 4
            assert all(sum(x*u % m for x in s) == 2*m for u in range(1, m, 2))
            assert sorted(s) == sorted(x*pow(5, 1 << (k-1), m) % m for x in s)
    # Relative translations. Opposite signs force zero on all three central vertices.
    for u in range(1 << (k-1)):
        shifted = {(e, (i+u) % (1 << e)): z for (e, i), z in core.items()}
        if u:
            assert any(shifted.get(i) == -1 for i in path)
        assert all(shifted[i] == 1 for i in ((0, 0), (1, 0), (1, 1)))
        if k <= 8:
            for s in (-1, 1):
                combined = Counter(core)
                combined.update({i: s*z for i, z in shifted.items()})
                assert (cost(k, combined) == 2*b) == (s == 1 and u == 0)
    print("degree", 4 << k, "lock size", len(extras))


def fano():
    # All seven translates of the difference set {0,1,3} modulo 7.
    rows = [{(i+j) % 7 for j in (0, 1, 3)} for i in range(7)]
    assert all(len(s & t) == 1 for s, t in combinations(rows, 2))
    assert all(sum(i in s for s in rows) == 3 for i in range(7))
    # Every four rows either have no triple point, or have a unique one.
    for J in combinations(rows, 4):
        counts = Counter(i for s in J for i in s)
        assert max(counts.values()) == 2 or list(counts.values()).count(3) == 1
    A = [s for s in rows if 0 in s]
    B = [s for s in rows if 0 not in s]
    P = B.pop()
    u = [Fraction(2*int(i == 0)+int(i in P), 5) for i in range(7)]
    pairs = [next(iter(s & t)) for s, t in combinations(B, 2)]
    v = [Fraction(pairs.count(i), 3) for i in range(7)]
    assert sum(u) == 1 == sum(v)
    assert min(max(sum(d[i] for i in s) for d in (u, v)) for s in rows) == Fraction(3, 5)
    print("Fano critical losses", Fraction(4, 7), Fraction(2, 5), 0)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for k in range(2, 9):
        check_forms(k)
    for k in range(3, 17):
        check_markers(k)
    fano()
