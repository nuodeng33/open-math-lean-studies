"""Exact finite certificates for PERSISTENT-SHORT-WINDOWS.md."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

from verify_o8_tied_mask_potential import cross, dot, grid, label, mul, sub, total


RAYS = {8: (12, -1, -2), 13: (37, -2, -3),
        14: (35, -2, -3), 16: (105, -5, -7)}
LOW = F(98620, 100000)
HIGH = F(98635, 100000)


def components(edges):
    # Only nontrivial strong components need further tests.
    reach = {}
    for v in edges:
        todo, seen = [v], {v}
        while todo:
            for t in edges[todo.pop()]:
                if t not in seen:
                    todo.append(t)
                    seen.add(t)
        reach[v] = seen
    groups = {frozenset(w for w in reach[v] if v in reach[w]) for v in edges}
    return [g for g in groups if len(g) > 1]


class Ray:
    def __init__(self, L):
        self.L = L
        self.u = u = RAYS[L]
        points = grid(L)
        strict = [x for x in points if dot(u, x) > 0]
        self.X = X = sorted((x for x in points if dot(u, x) == 0), key=lambda x:x[2])
        assert strict and all(x[2] < L for x in strict+X)
        assert [label(x) for x in X] == ([-1, 1, 1] if L == 16 else [-1, -1, 1, 1])
        assert dot(u, (1, (L+1)//2, 0)) >= 0
        n = len(X)
        self.end = (1 << n)-1
        masks = sorted({(1 << j)-1 for j in range(n+1)}
                       | {self.end ^ ((1 << j)-1) for j in range(n+1)})
        h0 = total(*(mul(label(x), x) for x in strict))
        assert not dot(h0, u)
        self.h = h = {k: total(h0, *(mul(label(x), x) for i, x in enumerate(X)
                                     if k >> i & 1)) for k in masks}
        self.d = {k: tuple(dot(x, g) for x in X) for k, g in h.items()}
        for m, t in product(masks, repeat=2):
            assert m == t or any(cross(h[m], h[t]))
            assert dot(h[m], h[t]) >= dot(h0, h0)+bool(m or t)
        # h[m] = a P - b Z with a,b > 0.
        for m, g in h.items():
            b = F(X[-1][1]*g[0]-g[1], X[0][1]-X[-1][1])
            a = b+g[0]
            assert a > 0 and b > 0 and g == sub(mul(a, X[-1]), mul(b, X[0]))
            assert self.d[m][0] < 0 < self.d[m][-1]
        self.pairs = [(x, y) for x, y in product(masks, repeat=2)
                      if self.step(x, y, 1)]

    def step(self, x, y, sign):
        # At zero projection the correction is strictly negative.
        return all(not ((x ^ y) >> k & 1) or (sign*a > 0) == bool(y >> k & 1)
                   for k, a in enumerate(self.d[x]))

    def triple(self, x, y, z, sign, changes, lo, hi, near):
        partial = next((v for v in (x, y, z) if v not in (0, self.end)), None)
        # A partial mask is a suffix iff the highest coin gate is on.
        favorable = partial is not None and ((partial >> (len(self.X)-1)) == (sign > 0))
        for k in range(len(self.X)):
            if not ((x ^ z) >> k & 1):
                continue
            orient = sign*(1 if z >> k & 1 else -1)
            a, b = orient*self.d[x][k], orient*self.d[y][k]
            if a == b:
                if a == 0 and z >> k & 1:
                    return False
                if a < 0 and (not near or (x == partial and favorable)):
                    return False
            elif not near:
                if a < min(lo*b, hi*b):
                    return False
            elif a < b:
                if changes.bit_count() >= 2:
                    return False
                assert partial is not None
                if not ((a > 0 and favorable) or (b < 0 and not favorable)):
                    return False
        return True

    def admissible(self, word, powers, near):
        # Keep the interval of possible accumulated translations for each gate.
        n = len(self.X)
        if near:
            changed = 0
            for x, y in word:
                changed |= (x ^ y) | (word[0][0] ^ x)
            if changed.bit_count() < 2:
                return True
        lower, upper = [None]*n, [None]*n
        left, right = [0]*n, [0]*n
        it = iter(powers)
        for pair in word:
            for m in pair:
                lo, hi = next(it)
                for i, a in enumerate(self.d[m]):
                    if m >> i & 1:
                        if lower[i] is None or lower[i] < -right[i]:
                            lower[i] = -right[i]
                    elif upper[i] is None or upper[i] > -left[i]:
                        upper[i] = -left[i]
                    left[i] += a*(lo if a >= 0 else hi)
                    right[i] += a*(hi if a >= 0 else lo)
        # At the first vertex gates are affine in their coin coordinate.
        mins, maxs = [], []
        for i, j in product(range(n), repeat=2):
            if lower[i] is None or upper[j] is None:
                continue
            b = upper[j]-lower[i]
            a = self.X[j][2]-self.X[i][2]
            if a == 0 and b < 0:
                return False
            if a > 0:
                maxs.append((b, a))
            if a < 0:
                mins.append((-b, -a))
        return all(b*d <= a*c for b,c in mins for a,d in maxs)

    def graph(self, lo, hi, near=False, depth=5):
        # Clear denominators of all powers once at each parameter interval.
        u, v = lo.numerator, lo.denominator
        w, z = hi.numerator, hi.denominator
        powers = []
        for i in range(2*depth):
            a = u**i*v**(2*depth-i)*z**(2*depth)
            b = w**i*z**(2*depth-i)*v**(2*depth)
            powers.append((-b, -a) if i % 2 else (a, b))
        edges = {(p,): [] for p in self.pairs}
        for (x,y), (a,b) in product(self.pairs, repeat=2):
            changes = (x ^ y) | (y ^ a) | (a ^ b)
            if (self.step(y, a, -1)
                    and self.triple(x, y, a, 1, changes, lo, hi, near)
                    and self.triple(y, a, b, -1, changes, lo, hi, near)
                    and self.admissible(((x,y),(a,b)), powers, near)):
                edges[((x,y),)].append(((a,b),))
        for length in range(2, depth+1):
            groups = []
            for g in components(edges):
                if not near:
                    counts = {x:1 for x in g}
                    for k in range(1, 31):
                        counts = {x:sum(counts[y] for y in edges[x] if y in g) for x in g}
                        count = max(counts.values())
                        if count == 1 or count*hi**(4*k) < 1:
                            break
                    else:
                        groups.append(g)
                else:
                    groups.append(g)
            if not groups or length == depth:
                return [(set(x[0] for x in g), set((x[0],x[1]) for x in g))
                        for g in groups]
            new = {}
            for g in groups:
                for x in g:
                    for y in edges[x]:
                        if y in g:
                            word = x+(y[-1],)
                            new[word] = [y+(t[-1],) for t in edges[y] if t in g
                                         and self.admissible(word+(t[-1],), powers, near)]
            edges = new

    def scalar(self, group):
        if len(group) != 2:
            return False
        for sign in (1, -1):
            (a,b), (c,d) = group
            if sign < 0:
                a, b, c, d = b, a, d, c
            if b != d:
                continue
            for i in range(len(self.X)):
                if ((a ^ c) >> i & 1):
                    direction = 1 if c >> i & 1 else -1
                    if sign*direction*(self.d[a][i]-self.d[c][i]) > 0:
                        return True
        return False


def ordinary(ray, stats):
    def visit(lo, hi, depth):
        if depth < 7:
            visit(lo, (lo+hi)/2, depth+1)
            visit((lo+hi)/2, hi, depth+1)
            return
        kinds = set()
        for g, adj in ray.graph(lo, hi):
            if ray.scalar(g):
                kinds.add('scalar')
            elif (ray.L == 16 and lo >= F(983, 1000) and hi <= F(99, 100)
                  and g <= {(3,0),(3,4),(3,6),(3,7)}
                  and all(x[1] == 0 or y[1] == 0 for x,y in adj)):
                kinds.add('returns')
            else:
                assert depth < 16, (lo, hi, g, adj)
                visit(lo, (lo+hi)/2, depth+1)
                visit((lo+hi)/2, hi, depth+1)
                return
        stats['intervals'] += 1
        for k in kinds:
            stats[k] += 1

    visit(F(0), F(1), 0)


def core(ray, g, adj):
    # The admissible classes for the sign-dependent barrier.
    L = ray.L
    base = {(0,0), (0,8), (1,0), (1,1), (3,0), (3,1)}
    if L in (13,14):
        base |= {(8,8), (8,12)}
    if L == 16:
        base = {(0,0), (0,4), (1,0)}
    if L == 14:
        tail = {(3,3), (7,3), (7,7), (7,15)}
        assert g <= base | tail
        for x, y in adj:
            if y[0] == 7 and x[0] != 7:
                assert x == (3,3)
            if x == (3,3):
                assert y in {(3,3), (7,3), (7,7)}
            if y == (7,15):
                assert x == (7,3)
            if x == (7,3):
                assert y[0] == 7
            if x == (7,15):
                assert y[0] == 3
            if x == (7,7):
                assert y[0] in (3,7)
    else:
        assert g <= base
    top = 1 << (len(ray.X)-1)
    assert all(not (x & 1 and y & top) for x,y in base)
    active = [i for i in range(len(ray.X)) if L in (13,14) or i != len(ray.X)-2]
    e = ray.h[0]
    v = cross(e, ray.u)
    if dot(v, ray.X[0]) < 0:
        v = mul(-1, v)
    for i in active:
        x = ray.X[i]
        assert dot(v, x) > 0 and dot(e, x)*label(x) > 0
    for sign in (-1, 1):
        orient = mul(sign, e)
        ref = ray.X[0 if sign < 0 else -1]
        rho = F(dot(v, ref), dot(orient, ref))
        ell = sub(mul(rho, orient), v)
        assert all(dot(ell, ray.X[i]) <= 0 for i in active)
        assert all(sign*dot(ell, ray.h[m]) > 0 for m in ray.h)
    for x,y in base:
        for i,t in enumerate(ray.X):
            if (x ^ y) >> i & 1:
                assert (y >> i & 1) == (label(t) > 0)
    for (x,y),(z,t) in adj:
        if (x,y) in base and (z,t) in base:
            for i,a in enumerate(ray.X):
                if (y ^ z) >> i & 1:
                    assert (z >> i & 1) == (label(a) < 0)


def near_components(ray):
    gs = ray.graph(F(1), F(1), True)
    assert len(gs) == {8:2, 13:2, 14:1, 16:6}[ray.L]
    cycle = {(3,1),(3,7)} if ray.L == 16 else {(7,3),(7,15)}
    for g, adj in gs:
        if g == cycle:
            assert all(a != b for a,b in adj)
            assert dot(ray.X[0], sub(ray.X[-2], ray.X[-1])) > 0
        elif ray.L == 16 and g == {(6,4), (6,6), (7,6)}:
            assert all(x == (6,4) for x,y in adj if y == (7,6))
        elif ray.L == 16 and g in ({(6,4),(7,4)}, {(7,4),(7,6)}, {(3,0),(3,4)}):
            pass
        else:
            core(ray, g, adj)
    if ray.L == 14:
        a, b, c, d = ray.X
        assert [ray.d[m][1:] for m in (3,7,15)] == [
            (-2562,-98,1134), (-2476,0,1238), (-2410,104,1361)]
        assert dot(ray.h[0], ray.h[0]) == 109307
        assert dot(ray.h[7], ray.h[7]) == 121324
        assert ray.h[7] == mul(-F(121324,2476), sub(b, mul(F(86,98), c)))
        assert mul(2,d) == sub(mul(3,c), b)
        assert dot(b, sub(c,d)) == 20
        assert 98+2476*F(98,86) < 3000
    if ray.L == 16:
        assert ray.d == {0:(-5706,-530,4646), 1:(-5928,-679,4570),
                         3:(-5779,-529,4721), 4:(-5630,-379,4872),
                         6:(-5481,-229,5023), 7:(-5703,-378,4947)}
    print('near components', len(gs))


def return_checks():
    # L=16, J in [0.983,0.990]. Delta-Z and delta-P over a 0 middle.
    a = lambda q: 5706-5779*q
    b = lambda q: 4721*q-4646
    lo, hi = F(983,1000), F(99,100)
    assert a(HIGH) > 3
    assert a(HIGH) < 225*(1-HIGH**2)
    assert b(LOW) < 377*LOW**2*(1-LOW**2)
    assert b(hi)/lo**2 < 32 and 32+b(hi)-301+hi**2*b(hi) < 0
    assert F(8,5)*(1+lo**2) > 3
    start = F(5706-F(8,5),5779)
    assert a(start) < 76*(1-start**2)
    # Both a(q)-225(1-q^2) and a(q)-76(1-q^2) decrease here.
    assert -5779+450*hi < 0
    weights = [HIGH**(4*k) for k in range(120)]
    tail = 2*HIGH**480/(1-HIGH**4)
    worst = 0
    for p in range(98620, 98635):
        l,r = F(p,100000), F(p+1,100000)
        mass = tail
        low = high = 0
        for k in range(1,120):
            high += b(r)*r**(2*k-2)
            for drop in (226,377):
                if low <= drop <= high+b(r)/l**2:
                    mass += weights[k]
            low += b(l)*l**(2*k-2)
        worst = max(worst, mass)
    assert worst < F(4,5)
    print('15 return intervals, maximum upper weight', float(worst))


def main():
    for L in RAYS:
        r = Ray(L)
        stats = Counter()
        ordinary(r, stats)
        print('L', L, dict(stats))
        near_components(r)
    return_checks()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
