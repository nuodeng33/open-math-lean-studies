"""Finite weight bounds in ODD-RETURN-WINDOWS.md.

Evaluate exact rational geometric series on the affine recurrence with
bounded errors. The finite constants here are examples, not step cutoffs.
"""
from collections import Counter
from fractions import Fraction as Q


def crossing_index(factor, bound):
    # smallest n with factor**(-n) <= bound
    lo, hi = -1, 1
    while 1 > bound*factor**hi:
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if 1 <= bound*factor**mid:
            hi = mid
        else:
            lo = mid
    return hi


def count(r, d, stats):
    # Use rd = 1/1000 or less, and |O(d)| <= d in (3).
    f = 1+r*d
    weight = f**-2
    free = 1/(1-weight)
    start = crossing_index(f, Q(5, 4)*r*d)
    forward = weight**start*free
    # Exercise both strict sides of the threshold 1 as well as 1 itself.
    for t in (-4*d, -d, Q(0), d, 2*d, 4*d, 6*d, Q(1, 40)):
        theta = 1+t
        low = (t-d)/(theta+d)
        high = (t+d)/(theta-d)
        if high <= 0:
            bb = 0
            stats['empty'] += 1
        else:
            i = crossing_index(f, high)
            if low <= 0:
                bb = weight**i*free
                stats['infinite ranges'] += 1
            else:
                j = crossing_index(f, low)
                j += int(low*f**j == 1)
                bb = weight**i*free*(1-weight**(j-i))
                stats['finite ranges'] += 1
                assert (j-i)*t < 4
        assert bb < Q(1, 3)
        assert (1+free/(1-bb))*forward < 1
        stats['word sums'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    stats = Counter()
    assert (1+Q(1,4))**2/4/(1-Q(1,3)) == Q(75,128)
    for r in (3, 5, 23, 25, 31, 91):
        for s in (1000, 1500):
            count(r, Q(1, r*s), stats)
    print(dict(stats))
