"""Finite arithmetic checks for EITHER-ROW-AND-RADIAL-COST.md."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import exp, log, log1p
from random import Random


def entropy(stats):
    # Evaluate on a log scale. Even margins of 10**6 stay distinguishable.
    rng = Random(61827)
    for m in (1, 4, 16, 4096, 10**6):
        for _ in range(512):
            n = rng.randrange(1, 17)
            weights = [rng.randrange(1, 8) for _ in range(n)]
            total = sum(weights) + rng.randrange(0, 8)  # possible inactive inputs
            margin = [rng.randint(-m, m) if i == 0 else rng.randint(-m, 8*m)
                      for i in range(n)]
            if rng.randrange(2):
                margin = [abs(x) for x in margin]
            if rng.randrange(4) == 0:
                margin = [m] + [rng.randint(m, 8*m) for i in range(n-1)]
            logs = [log(w/total)-max(x, 0)-log1p(exp(-abs(x)))
                    for w, x in zip(weights, margin)]
            high = max(logs)
            scaled = [exp(x-high) for x in logs]
            neglog = -high-log(sum(scaled))
            mean = sum(s*x for s, x in zip(scaled, margin))/sum(scaled)
            upper = m+log(2*total/min(weights))
            assert mean <= neglog+1e-8 and neglog <= upper+1e-8
            stats["entropy comparisons"] += 1
            stats["tiny residual"] += neglog > 1000
            stats["positive radial"] += mean > 0


def mixed(stats):
    # Rational readouts on the unit circle. Row 1 has larger magnitude.
    alpha, b = F(1, 4), F(1, 5)
    rho, omega = F(1, 1024), F(1, 16)
    assert rho < min(b*b, alpha**2/16, F(1, 16), omega/4)
    for i in range(1, 101):
        x = F(i, 250)
        u, v = (1-x*x)/(1+x*x), 2*x/(1+x*x)
        assert u*u+v*v == 1 and u > v
        for w, other in product((alpha, 2*alpha, 1), (0, F(1, 2), 1)):
            if v*v < rho:
                assert v < b and u*w > v*other
                assert u*u*omega/2 >= omega/4
                stats["low coverage exclusions"] += 1
    for k, d in product((2, 5, 19, 80), (21, 40, 100)):
        large = (k+1)*d
        assert alpha*large > k and b*alpha*large > k+1
        for a in (5, 9, 16):
            margin = -(b*alpha*large-k)*a*a
            assert margin*omega/2+F(1, 2) < 0
            stats["radial exclusions"] += 1


def backward(stats):
    # Reverse inequality for a row's hidden square, written as a telescope.
    rng = Random(12204)
    for _ in range(160):
        a = rng.randrange(-16, 17)
        u2 = 100000
        states, q = [(a, u2, 0)], 0
        for _ in range(16):
            da, du2 = rng.randrange(-7, 8), rng.randrange(0, 15)
            q += da*da
            u2 += 2*a*da+du2
            a += da
            for old, height, cost in states:
                assert height-u2 <= old*old-a*a+q-cost
                stats["backward comparisons"] += 1
            states.append((a, u2, q))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats = Counter()
    entropy(stats)
    mixed(stats)
    backward(stats)
    assert stats["tiny residual"] > 0 and stats["low coverage exclusions"] > 0
    print(dict(stats))
