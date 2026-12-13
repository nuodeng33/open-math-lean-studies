"""Parallel-gradient two-step comparison in ONE-RECURRENT-GATE.md."""
from collections import Counter
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("enable assertions")

counts = Counter()
for j in range(1, 73):
    gamma = Q(j, j+1)
    for y in (Q(1, 1000), (1-gamma)/2):
        x = gamma*y
        for q in (gamma/3, gamma, (gamma+1)/2):
            # Two-dimensional Jacobian product minus identity.
            a, b = q*q+x*y-1, y-q*x
            c, d = x-q*y, y*x
            det = a*d-b*c
            assert det == q*(x*x+y*y)-2*x*y+x*x*y*y
            if q > gamma:
                assert x-q*y < 0
                counts['forced drop'] += 1
            else:
                assert det <= y*y*(-gamma*(1-gamma**2)+gamma**2*y*y) < 0
                counts['expanding'] += 1
                counts['threshold'] += q == gamma
            # An on-positive and an off-negative initial state.
            P = (1-q)*x/100
            for on in (False, True):
                s, slope = (1, y) if on else (-1, x)
                z = s*P/100
                N = q*P-s*slope*z
                assert 0 < N < q*P
                zz = z+s*P*slope-P**2
                assert s*zz > 0
                z_next = zz-s*N*slope-N**2
                assert s*(z_next-z) > 0
                counts['two-step signs'] += 1

print(dict(counts))
