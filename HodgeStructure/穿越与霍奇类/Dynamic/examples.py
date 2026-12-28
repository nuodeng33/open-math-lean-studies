"""Check the finite recurrence on actual Gram matrices.

Only the first 2*s moments are used for fitting. Vary every free variable
in the same linear system, then compare the extrapolations with direct sums.
Use Python 3.10+ with assertions enabled. No third-party packages.
"""
from fractions import Fraction
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O to keep all exact checks.")


def solve(table):
    """Return three choices for all free entries after exact row reduction."""
    size = len(table)
    rows = [list(map(Fraction, row)) for row in table]
    pivots = []
    for j in range(size):
        i = len(pivots)
        k = next((k for k in range(i, size) if rows[k][j]), None)
        if k is None:
            continue
        rows[i], rows[k] = rows[k], rows[i]
        pivot = rows[i][j]
        rows[i] = [x / pivot for x in rows[i]]
        for k in range(size):
            if k == i:
                continue
            c = rows[k][j]
            rows[k] = [x - c*y for x, y in zip(rows[k], rows[i])]
        pivots.append(j)
    assert all(not any(row) for row in rows[len(pivots):])
    free = [i for i in range(size) if i not in pivots]
    for fill in (0, 1, -3):
        result = [Fraction(fill)] * size
        for i, j in enumerate(pivots):
            result[j] = rows[i][-1] - sum(rows[i][k]*result[k] for k in free)
        for row in table:
            assert sum(x*y for x, y in zip(row[:-1], result)) == row[-1]
        yield result, bool(free)


def check():
    total = singular = signed = checks = 0
    examples = [
        [(0,), (1,), (-1,)],
        [(0,), (0,), (0,)],
        [(0, 0), (1, 1), (1, -2), (-2, 3)],
        [(0, 0), (1, 2), (-2, 1), (1, 2)],
        [(0,), (1,), (2,), (-1,), (-2,)],
    ]
    for z in examples:
        gram = [[sum(a*b for a, b in zip(x, y)) for x in z] for y in z]
        sites = {x for row in gram for x in row if x}
        for c in product((-1, 0, 1), repeat=len(z)):
            def direct(k):
                return sum(u*v*gram[i][j]**k for i, u in enumerate(c)
                           for j, v in enumerate(c))
            y = [direct(k) for k in range(1, 33)]
            for s in (len(sites), len(sites)+1):
                table = [y[i:i+s+1] for i in range(s)]
                for rule, deficient in solve(table):
                    result = y[:s]
                    for k in range(s, len(y)):
                        result.append(sum(w*result[k-s+j] for j, w in enumerate(rule)))
                    assert result == y
                    checks += len(result)
                total += 1
                singular += deficient
                signed += any(x < 0 for x in sites)
    assert (total, singular, signed, checks) == (918, 759, 702, 88128)
    print(f"Passed {total} Gram tests, {singular} singular, {signed} with negative entries.")
    print(f"Verified {checks} scalar values, including the starting terms.")


if __name__ == "__main__":
    check()
