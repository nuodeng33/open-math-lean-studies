"""Rational checks of the band arguments, not of a compactness cutoff."""
from collections import Counter
from fractions import Fraction as Q
from random import Random

rng = Random(731262)
stats = Counter()
B = 11
X = [(1, p, c) for p in range(6) for c in range(1, 6) if p != c]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def anchors():
    for _ in range(480):
        # Huge canceling heights, small hidden jumps.
        H = 10**rng.randint(3, 100)
        a = (1, -1, Q(rng.randint(1, 6), 1000))
        b = (1, -1, -Q(rng.randint(1, 6), 1000))
        t = a[2]/(a[2]-b[2])
        q = tuple(x+t*(y-x) for x, y in zip(a, b))
        assert q[2] == 0
        y = rng.choice((-1, 1))
        z = (H, H, Q(rng.randint(1, 100), 10))
        zp = tuple(val+Q(rng.randint(-10, 10), 10000) for val in z)
        avg = y*((1-t)*dot(a, z)+t*dot(b, zp))
        budget = t*sum(abs(bb)*abs(z0-z1) for bb, z0, z1 in zip(b, z, zp))
        assert y*dot(q, z) >= avg-budget
        stats['interpolated anchors'] += 1

    for _ in range(240):
        u = (2, 0, 0)
        uses = Counter()
        V = work = other = sq = 0
        signs = set()
        for _ in range(36):
            x = rng.choice(X)
            sign = 1 if x[2] > x[1] else -1
            a = sign*Q(rng.randint(1, 5), 32)
            weight = Q(rng.randint(1, 4), 16)
            z = dot(u, x)
            if rng.randrange(4) and z > 0:
                signs.add(sign)
                d = abs(a)*weight
                assert z >= uses[x]-B*other
                uses[x] += d
                V += d
                sq += d*d
                work += d*z
                u = tuple(t+d*j for t, j in zip(u, x))
            else:
                shift = tuple(Q(rng.randint(-4, 4), 512) for _ in range(3))
                other += sum(map(abs, shift))
                u = tuple(t+d for t, d in zip(u, shift))
        assert V*V <= len(X)*(2*work+2*B*other*V+sq)
        stats['both exclusive labels'] += len(signs) == 2


def partitions():
    for H in (8, 32, 1024):
        M, gamma = 4, Q(1, 8)
        steps = 700
        radius = [Q(rng.randrange(1, 8192), 1024)]
        mass = []
        for k in range(steps):
            e = Q(rng.randint(1, 10), 2**rng.randint(9, 20))
            mass.append(e)
            change = Q(rng.randint(-4, 5), 1024)
            radius.append(max(Q(1, 1024), min(2*M, radius[-1]+max(change, -B*H*e))))
        total = 0
        i = 0
        while i < steps:
            p = radius[i]
            total += p*p
            variation = cost = 0
            for j in range(i, steps):
                variation += abs(radius[j+1]-radius[j])+B*H*mass[j]
                cost += M*M*mass[j]
                if variation > gamma*p or cost > gamma*p*p:
                    assert gamma*p*p <= 2*M*variation+cost
                    stats['boundary steps'] += 1
                    stats['empty interiors'] += j == i
                    break
                assert abs(radius[j+1]-p) <= gamma*p
                assert cost <= gamma*p*p
                stats['interior updates'] += 1
            i = j+1
        S = sum(mass)
        tv = sum(abs(y-x) for x, y in zip(radius, radius[1:]))
        assert tv <= 2*M+2*B*H*S
        assert total <= 4*M*M+(2*M*(tv+B*H*S)+M*M*S)/gamma


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    anchors()
    partitions()
    assert stats['both exclusive labels'] and stats['interior updates'] and stats['empty interiors']
    print(dict(stats))
