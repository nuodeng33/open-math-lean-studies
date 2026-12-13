"""Exact cone, mass and cover checks for DIAGONAL-COVER-MARGIN.md."""
from collections import Counter
from itertools import product
from random import Random

from verify_o8_bounded_offsets import data, dot, n2

stats = Counter()
rng = Random(54162)


def gate(row, x):
    return dot(row, x) > 0


def test(L, sign):
    grid = [x for x, y in data(L) if y == sign]
    line = sorted([x for x in grid if abs(x[1]-x[2]) == 1], key=lambda x: sum(x))
    h = (L+1)//2
    n, probe = (1, h, 1), (1, h, 0)
    prefixes, suffixes = {}, {}
    for D in range(1, 11):
        for b, r in product(range(-D, D+1), range(-D*2, 2*D+1)):
            v = r+sign*D
            row = (b, r, v)
            assert (D+b)**2 <= 3*n2(row)
            left = h*dot(n, row)-(h+1)*dot(probe, row)
            assert sign*left >= (h-1)*D
            stats['row bounds'] += 1
            odd = [i for i, x in enumerate(line) if gate(row, x)]
            if not odd:
                continue
            if len(odd) == len(line):
                assert all(gate(row, x) for x in grid)
                stats['full odd coverage'] += 1
            elif odd[0] == 0:
                assert odd == list(range(len(odd)))
                prefixes.setdefault(len(odd), []).append(row)
            else:
                assert odd == list(range(odd[0], len(line)))
                assert 0 < r+v <= D and 2*b < -D
                assert 3*(D+b)**2 <= n2(row)
                suffixes.setdefault(odd[0], []).append(row)

    for k, rows in prefixes.items():
        for j, ends in suffixes.items():
            if j > k:
                continue
            for first in rng.sample(rows, min(len(rows), 5)):
                for second in rng.sample(ends, min(len(ends), 5)):
                    assert all(gate(first, x) or gate(second, x) for x in grid)
                    stats['two rows'] += 1
                    stats['adjacent only'] += j == k


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    for L in (4, 5, 8, 12, 17):
        for s in (-1, 1):
            test(L, s)
    print(dict(stats))
    assert all(stats.values())
