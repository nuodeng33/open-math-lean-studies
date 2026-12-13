"""Exact finite algebra checks for LOGARITHMIC-MARGIN-ENTRY.md.

Run with python -B. No long trajectory or norm threshold is simulated.
"""
from collections import Counter
from fractions import Fraction as Q
from random import Random


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def diff(x, y):
    return tuple(a-b for a, b in zip(x, y))


def project(x, basis):
    for g in basis:
        k = Q(dot(x, g), dot(g, g))
        x = tuple(a-k*b for a, b in zip(x, g))
    return x


def rank_checks(rng, counts):
    points = [(1, p, c) for p in range(5) for c in range(1, 5) if p != c]
    for _ in range(320):
        normals = rng.sample(points, rng.randint(1, 7))
        weights = [Q(rng.choice((-1, 1)), len(normals)) for _ in normals]
        def active(x):
            return tuple(dot(x, g) > 0 for g in normals)
        def grad(x):
            mask = active(x)
            return tuple(sum(b*g[i] for b, g, on in zip(weights, normals, mask)
                             if on) for i in range(3))
        def value(x):
            return sum(b*max(0, dot(x, g)) for g, b in zip(normals, weights))
        path = [tuple(Q(rng.randint(-10, 10), 8) for _ in range(3))]
        for _ in range(rng.randint(3, 12)):
            step = grad(path[-1])
            path.append(tuple(x+y+Q(rng.randint(-1, 1), 1024)
                              for x, y in zip(path[-1], step)))
        masks = list(map(active, path))
        basis = []
        for i, g in enumerate(normals):
            if any(mask[i] != masks[0][i] for mask in masks):
                v = project(g, basis)
                if dot(v, v):
                    basis.append(v)
        counts[f"rank {len(basis)}"] += 1
        pg = project(grad(path[0]), basis)
        assert all(project(grad(x), basis) == pg for x in path)
        displacement = diff(path[-1], path[0])
        discrepancy = value(path[-1])-value(path[0])-dot(pg, displacement)
        gap0 = diff(path[0], project(path[0], basis))
        gap1 = diff(path[-1], project(path[-1], basis))
        assert discrepancy**2 <= 2*81*(dot(gap0, gap0)+dot(gap1, gap1))
        n = len(path)-1
        for k in range(1, n):
            v0, v1 = diff(path[k], path[0]), diff(path[-1], path[k])
            assert Q(dot(displacement, displacement), n) <= (
                Q(dot(v0, v0), k)+Q(dot(v1, v1), n-k))
            counts["Jensen splits"] += 1


def scale_checks(counts):
    for N in (2, 5, 10, 100, 10**6):
        eps = Q(1, N**4)
        T = N**24
        tau = Q(1, N**31)
        assert eps**-5/T == eps and T*tau*N*N == Q(1, N**5)
        d = Q(0)
        for j in range(1, 4):
            d = 5*(1/eps+d/eps**2)
            assert d <= 6**j * eps**(1-2*j)
            counts["rank error bounds"] += 1
        for W in (Q(1, 5), Q(1, 9), Q(1, N*N)):
            for psi in (W, W+Q(1, N*N)):
                G2 = 4*psi**2+psi**2/3
                X = 1+4*tau*T*psi
                next_W = (W+tau*T*G2)/X
                assert X*(next_W-W)/(tau*T) == psi**2/3+4*psi*(psi-W)
                counts["normalized increments"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats = Counter()
    rank_checks(Random(7712), stats)
    scale_checks(stats)
    assert all(stats[f"rank {j}"] for j in range(4))
    print(dict(stats))
