"""Exact finite comparator checks for HINGE-COST-AT-THE-AXIS.md."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from random import Random


def check(rng, bits, n, sign, stats):
    # Positive variables are magnitudes. Relative to sign the weak row is negative.
    strong = F(rng.randrange(16, 33), 16)
    eps = F(1, 1 << bits)
    weak = eps
    anchor = []
    for i in range(n):
        j = F(rng.randrange(1, 17), 2)
        l = (strong*j-eps)/weak * F(rng.randrange(8, 65), 8)
        anchor.append((j, l))
    alpha = max([F(0)]+[max(0, strong*j-eps)/l for j, l in anchor])
    assert 0 <= alpha <= weak
    for j, l in anchor:
        assert alpha*l-strong*j >= -eps
    for j, l in ((F(0), 3/eps), (eps, 2*eps)):
        assert alpha*l-strong*j >= -2*eps
    # Reducing the weak coefficient on the strong label cannot hurt.
    for j, l in ((1, 1/eps), (2, 2/eps), (0, F(1, 32))):
        assert strong*j-alpha*l >= strong*j-weak*l
    stats["anchors"] += 1
    stats["strict reductions"] += alpha < weak
    a = strong*F(rng.randrange(4, 13), 8)
    now = [(j*F(rng.randrange(4, 11), 8), l*F(rng.randrange(6, 17), 8))
           for j, l in anchor]
    b = max([weak/16]+[a*j/l for j, l in now])
    assert all(b*l >= a*j for j, l in now)
    assert alpha <= 8*b
    for z in (eps, 1, 17, 1/eps):
        y = sign
        actual = y*(-sign*b)*z
        compare = y*(-sign*alpha)*z
        assert compare >= -8*max(-actual, F(0))
        stats["exclusive estimates"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats = Counter()
    rng = Random(1298)
    for bits, n, s, _ in product((5, 12, 38, 80, 257), (0, 1, 2, 7), (-1, 1), range(40)):
        check(rng, bits, n, s, stats)
    print(dict(stats))
