"""Finite combinatorics for the error-charge and signed-probability estimates."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random

rng = Random(9789)
stats = Counter()


def bit_tests():
    # Per row: never stops, passes positive or negative test, or freezes.
    # Dead outputs include exact ties and cancellations.
    cases = (None, 'P', 'N', -2, -1, 0, 1, 2)
    for m in range(1, 5):
        for events in product(cases, repeat=m):
            z = bit = pos = neg = 0
            tested_negative = False
            for e in events:
                if isinstance(e, int):
                    z += e
                if e == 'N':
                    tested_negative = True
                bn = int(z > 0 and not tested_negative)
                pos += int(bn > bit)
                neg += int(bn < bit)
                bit = bn
            assert pos+neg <= m+1
            assert pos-neg == (('N' not in events) and
                               sum(e for e in events if isinstance(e, int)) > 0)
            stats['finite histories'] += 1
            stats['downward changes'] += neg


def charge_tests():
    for m in (2, 3, 4, 8):
        eta = Q(1, 4)
        left = Q(0)
        paid = Q(0)
        pieces = 1
        for _ in range(512):
            masks = [rng.randrange(1 << m) for _ in range(9)]
            w = [Q(rng.randint(1, 10), 90) for _ in masks]
            wrong = [rng.choice((True, False)) and mask != 0 for mask in masks]
            tested = rng.randrange(1, 1 << m)
            locked = tested | rng.randrange(1 << m)
            e = sum(b for mask, b in zip(masks, w) if mask & locked)
            error = sum(b for mask, b, bad in zip(masks, w, wrong)
                        if bad and not mask & tested)
            actual = sum(b for mask, b, bad in zip(masks, w, wrong)
                         if bad or mask & locked)
            assert actual <= e+error and actual <= 1
            extra = eta*actual
            if left+extra > 1:
                assert left > Q(1, 2)
                pieces += 1
                left = 0
            left += extra
            paid += eta*(e+error)
            assert pieces <= 1+2*paid
            stats['mass comparisons'] += 1
            stats['discounted error steps'] += int(0 < error < 1)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    bit_tests()
    charge_tests()
    print(dict(stats))
    assert all(stats.values())
