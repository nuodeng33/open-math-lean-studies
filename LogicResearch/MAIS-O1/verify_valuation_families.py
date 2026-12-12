"""Replay the valuation-family obstruction after abstracting the finite truth table."""
from itertools import combinations
from random import Random


def satisfies(family, initial, target, pairs):
    return (not family & ~initial and bool(family & ~target) and
            all(family & ~body or not family & ~out for body, out in pairs))


def compress(initial, target, pairs):
    current = initial
    for _ in range(len(pairs)+1):
        last = current
        for body, out in pairs:
            if not current & ~body:
                current &= out
        if last == current:
            break
    else:
        raise AssertionError("closure failed to stabilize")
    if not current & ~target:
        return 0
    def pick(a):
        return a & -a
    result = pick(current & ~target)
    for body, _ in pairs:
        result |= pick(current & ~body)
    assert result.bit_count() <= len(pairs)+1
    assert satisfies(result, initial, target, pairs)
    return result


def check(size, initial, target, pairs):
    result = compress(initial, target, pairs)
    brute = any(satisfies(mask, initial, target, pairs)
                for mask in range(1, 1 << size))
    assert bool(result) == brute
    return result.bit_count()


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rows = 3
    universe = 1 << rows
    constraints = [(u, v) for u in range(universe) for v in range(universe)]
    count = 0
    for initial in range(universe):
        for target in range(universe):
            for pair in combinations(constraints, 2):
                check(rows, initial, target, pair)
                count += 1
    print("Exhaustive three-row two-pair tests", count)
    rng = Random(183021)
    for _ in range(2000):
        n = rng.randint(1, 8)
        def bits():
            return rng.randrange(1 << n)
        pairs = [(bits(), bits()) for _ in range(rng.randrange(12))]
        initial, target = bits(), bits()
        size = check(n, initial, target, pairs)
        assert bool(size) == bool(check(n, initial, target, pairs[::-1]))
    print("Random tables and reversed rule order", 2000)
    # General abstract tables can require all r+1 witnesses.
    # Only row 0 falsifies the goal. It forces one separate dissent per body.
    for r in range(1, 12):
        all_rows = (1 << (r+1))-1
        target = all_rows ^ 1
        pairs = [(all_rows ^ (1 << i), target) for i in range(1, r+1)]
        assert check(r+1, all_rows, target, pairs) == r+1
        for j in range(r+1):
            assert not satisfies(all_rows ^ (1 << j), all_rows, target, pairs)
    # A literal one-atom disagreement forces two valuations if the target
    # is the disjunction of the two generalized atoms, both here false.
    assert check(2, 3, 0, [(1, 0), (2, 0)]) == 2
    print("Dissent witnesses and two-valuation example PASS")


if __name__ == "__main__":
    main()
