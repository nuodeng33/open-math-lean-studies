"""Finite algebra checks for DIRECTION-CONVERGENCE.md. Use python -B."""
from collections import Counter
from fractions import Fraction as Q
from random import Random

from verify_o8_bounded_offsets import dot, n2, add, mul

stats = Counter()
rng = Random(834046)


def rows():
    for _ in range(720):
        # Rational unit vector by stereographic projection.
        t, s = Q(rng.randrange(-6, 7), 4), Q(rng.randrange(-6, 7), 4)
        e = mul(1/(1+t*t+s*s), (2*t, 2*s, 1-t*t-s*s))
        assert n2(e) == 1
        a = Q(rng.randrange(-30, 31), 16)
        d = Q(rng.randrange(0, 15), 8)
        h = mul(d, e)
        u = tuple(Q(rng.randrange(-30, 31), 16) for _ in range(3))
        p = (a*a+n2(u))/2
        defect = p*d-a*dot(u, h)
        assert defect == d*n2(add(u, mul(-a, e)))/2 >= 0
        v = mul(Q(rng.randrange(12), 11), e)
        assert n2(add(mul(a, u), mul(-p, v))) <= 2*p*(p-a*dot(u, v))
        psi = Q(rng.randrange(1, 12), 10)
        r = add(mul(a, h), mul(-2*psi, u))
        b = dot(u, h)-2*psi*a
        assert dot(h, r)+2*psi*b == a*(d*d-4*psi*psi)
        stats['rational rows'] += 1


def threshold():
    for m in range(1, 129):
        delta = Q(1, 3*m+5)
        gamma = 1/(1+delta)
        assert Q(1, 2) < gamma < 1
        assert (1-gamma)/(2*gamma-1) == delta/(1-delta)
        assert 1/delta-1 == 3*m+4
        # Choose r with integral powers at the separation thresholds.
        for trial in range(4):
            z = Q(1, 2+trial)
            amps = [rng.choice((Q(0), z**rng.randrange(1, m+4), Q(1, 2)))
                    for _ in range(m)]
            occupied = set()
            for a in amps:
                k = next((j for j in range(1, m+2) if z**(j+1) < a <= z**j), None)
                if k:
                    occupied.add(k)
            k = next(j for j in range(1, m+2) if j not in occupied)
            t = delta*k
            assert all(a > z**k or a <= z**(k+1) for a in amps)
            assert 1-t >= 2*(t+delta)
            assert (1-t)+(t+delta) == 1+delta
            stats['separations'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    rows()
    threshold()
    print(dict(stats))
