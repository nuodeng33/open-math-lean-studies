"""Rational forcing tests, not a verification of infinite trajectories."""
from fractions import Fraction as Q
from random import Random
from collections import Counter

rng = Random(781239)
stats = Counter()


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def row_tests():
    for L in (4, 6, 10):
        B = 2*L+1
        step = Q(1, 512*B**3)
        grid = [(1, p, c) for p in range(L+1) for c in range(1, L+1) if p != c]
        for _ in range(56):
            inputs = rng.sample(grid, 9)
            weights = [Q(rng.randint(1, 8), 72) for x in inputs]
            before = [0]*len(inputs)
            after = before.copy()
            c, ds = 0, 0
            for j in range(rng.randint(2, 5)):
                s = rng.choice((-1, 1))
                t = 2**rng.randint(1, 12)
                u = (rng.randint(-t, t), -s*t//2, s*t//2)
                a = s*t
                active = [k for k, x in enumerate(inputs) if dot(x, u) > 0]
                r = sum(weights[k] for k in active)
                h = [sum(weights[k]*(1 if inputs[k][2] > inputs[k][1] else -1)
                         * inputs[k][i] for k in active) for i in range(3)]
                up = tuple(v+step*a*w for v, w in zip(u, h))
                ap = a+step*dot(u, h)
                tp = s*(up[2]-up[1])
                assert tp*tp-t*t >= step*r*t*t
                c += (a*a+dot(u, u))*r
                ds += tp*tp-t*t
                for k, x in enumerate(inputs):
                    before[k] += a*max(0, dot(u, x))
                    after[k] += ap*max(0, dot(up, x))
                stats['controlled rows'] += 1
            z1 = sum(w*abs(val) for w, val in zip(weights, before))
            z2 = max(abs(u-v) for u, v in zip(after, before))/step
            assert 2*z1 <= B*c and z2 <= 3*B*B*c
            assert step*c <= 3*ds
            stats['multi-row charges'] += 1
            stats['mixed changes'] += min(before) < 0 < max(before)


def segment_tests():
    for j in range(1, 61):
        eta = Q(1, 2*j+1)
        count = -((-eta.denominator)//2)
        assert Q(1, 2) <= count*eta <= 1
        for B in (9, 11, 25):
            M = Q(rng.randint(5, 500))
            K = M*M*rng.randint(1, 40)
            high = 4*K/M+10*B**2*M
            for distance in (0, count//2, count-1):
                z = high-5*B**2*M*eta*distance
                assert M*z/2 > K
                stats['outside windows'] += 1
            for ratio in (Q(1, 2), Q(3, 4), Q(1)):
                amplitude = M*ratio
                offset = Q(rng.randint(0, 100))
                drift = Q(rng.randint(1, 30), 37)
                h = offset/amplitude
                assert M*(h+drift) <= 2*offset+M*drift
                stats['wrong gate transfers'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    row_tests()
    segment_tests()
    print(dict(stats))
    assert all(stats.values())
