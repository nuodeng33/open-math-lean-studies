"""Finite checks for POSITIVE-MARGIN-LEVELS.md. Run with python -B.

Projection and reconstruction tests do not presume that an arbitrary
constructed vector is stationary. The growth replay uses the true update.
"""
from collections import Counter
from fractions import Fraction as Q
from math import exp, log, sqrt
from random import Random


def grid(L):
    return [((1, p, c), 1 if c > p else -1) for p in range(L+1)
            for c in range(1, L+1) if p != c]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def project(v, ties):
    basis = []
    for g in ties:
        z = list(g)
        for b in basis:
            q = Q(dot(z, b), dot(b, b))
            z = [a-q*t for a, t in zip(z, b)]
        if dot(z, z):
            basis.append(z)
    p = list(v)
    for b in basis:
        q = Q(dot(p, b), dot(b, b))
        p = [a-q*t for a, t in zip(p, b)]
    return p


def projection_checks(stats, rng):
    for L in (4, 5, 8, 11):
        data = grid(L)
        for _ in range(60):
            normal = rng.choice([(1, 1, -1), (1, -1, 1), (-2, 1, 0), (0, 0, 1)])
            weights = [rng.randint(1, 12) for _ in data]
            mu = [Q(r, sum(weights)) for r in weights]
            ties = [x for x, _ in data if dot(normal, x) == 0]
            H = [sum(t*y*x[j] for t, (x, y) in zip(mu, data) if dot(normal, x) > 0)
                 for j in range(3)]
            extra = [rng.randint(-3, 3) for _ in ties]
            H2 = [H[j]+sum(t*x[j] for t, x in zip(extra, ties)) for j in range(3)]
            proj = project(H, ties)
            assert proj == project(H2, ties)
            assert dot(normal, proj) == sum(
                t*y*max(0, dot(normal, x)) for t, (x, y) in zip(mu, data))
            assert all(dot(z, proj) == 0 for z in ties)
            assert dot(proj, proj) <= dot(H, H)
            stats["rational projections"] += 1


def growth_checks(stats):
    # Clear separation at the initial orientation, but no claim is made
    # that any given finite norm exceeds the unknown escape threshold.
    for L in (4, 7):
        data = grid(L)
        for eta in (0.2, 1.0, 5.0):
            theta = [[1.5, 0, -1.5, 1.5], [-1.5, 0, 1.5, -1.5]]
            for step in range(240):
                area = sum(dot(t, t) for t in theta)
                z = [[max(0., dot(t[1:], x)) for x, _ in data] for t in theta]
                f = [y*sum(t[0]*row[i] for t, row in zip(theta, z))
                     for i, (_, y) in enumerate(data)]
                assert min(f) > 0
                beta = [exp(-r)/(1+exp(-r))/len(data) for r in f]
                R = sum(beta)
                soft = -log(sum(exp(-r) for r in f)/len(data))
                assert min(f)-1e-12 <= soft <= min(f)+log(len(data))+1e-12
                assert exp(-soft)/2 <= R <= exp(-soft)*(1+1e-12)
                G = []
                for t, row in zip(theta, z):
                    h = [sum(b*y*x[j] for b, value, (x, y) in zip(beta, row, data)
                             if value > 0) for j in range(3)]
                    G.append([dot(h, t[1:]), *(t[0]*r for r in h)])
                out = [[a+eta*b for a, b in zip(t, g)] for t, g in zip(theta, G)]
                delta = sum(dot(t, t) for t in out)-area
                radial = 4*eta*dot(beta, f)+eta*eta*sum(dot(g, g) for g in G)
                assert abs(delta-radial) <= 1e-12*area
                assert delta > 0
                theta = out
                stats["logistic comparisons"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats = Counter()
    projection_checks(stats, Random(920014))
    growth_checks(stats)
    print(dict(stats))
