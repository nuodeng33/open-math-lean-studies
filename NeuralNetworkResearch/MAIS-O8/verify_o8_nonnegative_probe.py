"""Exact one-step inequalities for NONNEGATIVE-TRAINING-PROBE.md."""
from fractions import Fraction as Q
from collections import Counter
from random import Random

rng = Random(909891)
stats = Counter()


def pair():
    for L in (4, 6, 11):
        B = 2*L+1
        grid = [(1, p, c) for p in range(L+1) for c in range(1, L+1) if c < p]
        for _ in range(350):
            # Negative supplier j is active on a superset of b's negative inputs.
            supplier = rng.sample(grid, rng.randint(1, len(grid)))
            common = rng.sample(supplier, rng.randint(1, len(supplier)))
            x = rng.choice(common)
            q = Q(1, rng.randint(2, 15))
            p = q/Q(rng.randint(2, 20)*B*B)
            w = {y: q*rng.randint(1, 4) for y in supplier}

            def total(points):
                return sum(w[y]*sum(a*b for a, b in zip(x, y)) for y in points)

            Mj, Mb = total(supplier), total(common)
            assert Mj >= Mb >= q
            Pj, Pb = [B*B*p*Q(rng.randint(0, 100), 100) for _ in range(2)]
            a = Q(rng.randint(1, 10), rng.randint(1, 30))
            zj = Q(rng.randint(1, 40), 32)
            zb = Q(rng.randint(1, 40), 32)
            b = a*zj/zb*Q(rng.randint(1, 100), 100)
            zp = zj+a*(Mj-Pj)
            zn = zb-b*(Mb-Pb)
            assert zp >= zj+a*q/2
            delta = zp*zp+max(0, zn)**2-zj*zj-zb*zb
            linear = -2*B*B*p*zj*a+a*a*q*q/4
            assert delta >= linear >= -4*B**4*p*p/(q*q)*(zj*zj+zb*zb)
            stats['mixed steps'] += 1
            stats['deactivations'] += zn <= 0
            stats['strict nesting'] += len(supplier) > len(common)


def thresholds():
    # The variable h equals k^(-d). Use the conservative bound B²η ≤ 1.
    for j in range(5, 201):
        h = Q(1, j)
        assert h*h**3-h**7 > 0
        assert h-h**7 > 0 and h*h/2 > h**3
        assert h*h-h**7-2*h**3 > 0
        assert h-2*h**3 > h**3
        stats['threshold choices'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    pair()
    thresholds()
    print(dict(stats))
    assert all(stats.values())
