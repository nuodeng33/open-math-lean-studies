"""Local algebra for strict-accuracy results. No compactness cutoff is inferred."""
from collections import Counter
from fractions import Fraction as Q
from itertools import accumulate
from random import Random

rng = Random(317321)
stats = Counter()


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def det(x, y, z):
    return (y[1]-x[1])*(z[2]-x[2])-(z[1]-x[1])*(y[2]-x[2])


def row_checks():
    for s in (-1, 1):
        triple = ((1, 0, 1), (1, 0, 2), (1, 1, 2)) if s == 1 else (
            (1, 2, 1), (1, 3, 1), (1, 3, 2))
        assert abs(det(*triple)) == 1
        for L in (4, 5, 9):
            B = 2*L+1
            inputs = [(1, p, c) for p in range(L+1) for c in range(1, L+1) if c != p]
            b = Q(1, 64*B**3*L**2)
            for _ in range(36):
                u = (rng.randint(1, 20), rng.randint(0, 8), rng.randint(0, 8))
                a = s*rng.randint(1, 50)
                assert sum(dot(u, x) for x in triple)**2 * 400 >= dot(u, u)
                h = [0]*3
                tau = 0
                for x in inputs:
                    y = 1 if x[2] > x[1] else -1
                    w = b*rng.randint(1, 4) if s == y else b/(64*B*L**2)
                    tau += w
                    h = [v+w*y*r for v, r in zip(h, x)]
                assert tau <= Q(1, 8*B**3)
                c = b/20
                da = dot(h, u)
                assert s*da > 0 and 4*da**2 >= c**2*dot(u, u)
                assert 2*dot(h, h) >= b*b
                up = [v+a*r for v, r in zip(u, h)]
                J = a*a+dot(u, u)
                Jp = (a+da)**2+dot(up, up)
                assert Jp == J+4*a*da+da**2+a*a*dot(h, h)
                assert Jp >= (1+c*c/4)*J
                stats['bounded-row increases'] += 1


def retained_rows():
    for _ in range(120):
        masses = [[Q(rng.randint(0, 32), 256) for _ in range(72)] for _ in range(3)]
        t = [list(accumulate((1+r/2 for r in row), lambda a, b: a*b, initial=1))
             for row in masses]
        scale = max(row[-1] for row in t)
        b = Q(rng.randint(2, 7), 8)
        cost = 0
        for row, m in zip(t, masses):
            l = next((k for k, v in enumerate(row) if v >= b*scale), len(row))
            if l < len(row):
                assert row[l] <= 2*b*scale
                assert all(x < b*scale for x in row[:l])
                assert 1+sum(m[l:])/2 <= row[-1]/row[l] <= 1/b
                cost += sum(m[l:])
                stats['retention entries'] += 1
        assert cost <= 6*(1/b-1)
        stats['terminal horizons'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    row_checks()
    retained_rows()
    print(dict(stats))
