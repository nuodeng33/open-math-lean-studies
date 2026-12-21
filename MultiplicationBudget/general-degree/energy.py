"""Exact small-instance checks for ENERGY.md, using only Python's standard library.

Every overlap is represented by 2 ** (4 * integral), a rational number.
The random walks use a relaxation of admissible pivot data, not random circuits.
"""

from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from math import prod
from random import Random


@cache
def intervals(z, a):
    """Interval endpoints on the original degree scale, before taking logs."""
    assert a < z <= 2 * a
    bottom = Fraction(z * z, 4 * a)
    assert z - a <= bottom <= a
    assert Fraction(z * z, a) / bottom == 4  # total integral one
    return bottom, a


@cache
def overlap(z, a, v, h):
    """2 ** (4 * overlap); h = 0 denotes the zero function."""
    if not h:
        return 1
    return prod(
        max(1, Fraction(min(z, v), max(p, q)))
        for p, q in product(intervals(z, a), intervals(v, h))
    )


@cache
def worst(z, a, v):
    """Maximize independently over all possible shapes at the older pivot."""
    return max(
        (overlap(z, a, v, h) for h in range((v + 1) // 2, v)),
        default=1,
    )


def charges(old, a, b, z):
    assert a in old and b in old and a >= b
    assert z not in old and 0 < z <= a + b
    assert z == a + b or a + b in old
    cost = {
        v: (v > a) + (v > b) + int(v < b and a + v > z and a + v not in old)
        for v in old
    }
    pairs = [(v, a + v) for v in old if v <= b and a + v > z and a + v in old]
    assert len(set(sum(pairs, ()))) == 2 * len(pairs)
    assert all(cost[v] == 0 and cost[w] == 2 for v, w in pairs)
    total = sum(cost.values())
    assert total >= sum(v > z - a for v in old)
    if z <= a:
        assert total >= len(old)
    return cost, pairs


def all_small(limit):
    gates = drops = exceptional = collisions = 0
    for mask in range(1 << (limit - 1)):
        old = {1} | {j + 2 for j in range(limit - 1) if mask >> j & 1}
        for b, a in combinations_with_replacement(sorted(old), 2):
            top = a + b
            options = [top] if top not in old else sorted(set(range(2, top)) - old)
            for z in options:
                gates += 1
                drops += z < top
                cost, pairs = charges(old, a, b, z)
                if z <= a:
                    exceptional += 1
                    continue
                assert overlap(z, a, z, a) <= 16
                collisions += len(pairs)
                used = set()
                for v, w in pairs:
                    assert worst(z, a, v) * worst(z, a, w) <= 16
                    used.update((v, w))
                for v in old - used:
                    assert worst(z, a, v) <= 4 ** cost[v]
                assert prod(worst(z, a, v) for v in old) <= 4 ** sum(cost.values())
    print(
        "local cases, drops, z<=a, retained collisions:",
        gates,
        drops,
        exceptional,
        collisions,
    )


def sample(rng, n):
    old = {1}
    rows = []
    for _ in range(n):
        # Prefer dropping a previous degree whenever a missing pivot is available.
        options = [
            (a, b, z)
            for b, a in combinations_with_replacement(sorted(old), 2)
            if a + b in old
            for z in range(2, a + b)
            if z not in old
        ]
        if options and rng.randrange(4):
            a, b, z = rng.choice(options)
        else:
            choices = [
                (a, b)
                for b, a in combinations_with_replacement(sorted(old), 2)
                if a + b not in old
            ]
            a, b = rng.choice(choices)
            z = a + b
        cost, _ = charges(old, a, b, z)
        rows.append((z, a, sum(cost.values())))
        old.add(z)
    return rows


def check_walks():
    rng = Random(31657)
    tests = drops = 0
    for _ in range(80):
        rows = sample(rng, 15)
        for _ in range(24):
            subset = [row for row in rows if rng.randrange(5)]
            if not subset:
                continue
            maximum = max(z for z, _, _ in subset)
            d = rng.randrange(1, min(maximum, 8))
            prior = []
            deleted = discarded = 0
            for z, a, cost in subset:
                if z - a < d:
                    deleted += 1
                    discarded += cost
                    continue
                assert prod(overlap(z, a, v, h) for v, h in prior) <= 4**cost
                prior.append((z, a))
            assert 2 * discarded >= max(0, deleted - d) ** 2
            expense = sum(c + 1 for _, _, c in subset)
            # Inequality (1), exponentiated to avoid floating point arithmetic.
            assert (
                Fraction(4 * maximum, d) ** expense >= 2 ** max(0, len(subset) - d) ** 2
            )
            tests += 1
            drops += deleted
    print("subset checks, deleted indices counted with multiplicity:", tests, drops)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    all_small(10)
    check_walks()
