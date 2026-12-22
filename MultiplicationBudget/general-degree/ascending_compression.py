"""Exact combinatorics and rational coefficients for ASCENDING-COMPRESSION.md."""

from collections import Counter
from fractions import Fraction
from math import comb, gcd


def antichains(bound):
    for p in range(2, bound // 2 + 1):
        for q in range(1, p):
            if gcd(p, q) != 1:
                continue

            def generate(indices, lower, p=p, q=q):
                for a in range(lower + 1, bound // p + 1):
                    if q * a < 2:
                        continue
                    extended = indices + (a,)
                    if len(extended) > 1:
                        yield (
                            tuple(q * i for i in extended),
                            tuple(p * i for i in extended),
                        )
                    yield from generate(extended, a * p // q)

            yield from generate((), 0)


def mult(A, B):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*B)] for row in A]


def sub(A, B, alpha=1):
    return [[x - alpha * y for x, y in zip(row_a, row_b)] for row_a, row_b in zip(A, B)]


def empty(A):
    return not any(any(row) for row in A)


def check(bound=27):
    stats = Counter()
    positive = Counter()
    brackets = Counter()
    for rows, columns in antichains(bound):
        stats["total"] += 1
        peaks = [Fraction(i, row) for i, row in enumerate(rows, 1)]
        peak_indices = [i for i, f in enumerate(peaks) if f == max(peaks)]
        if len(peak_indices) == 1:
            stats["single"] += 1
            continue
        stats["multiple"] += 1
        L = len(peak_indices)
        assert peak_indices == list(range(L))
        h, p = rows[0], columns[0]
        assert rows[:L] == tuple(h * j for j in range(1, L + 1))
        assert columns[:L] == tuple(p * j for j in range(1, L + 1))
        if len(rows) > L:
            stats["trailing"] += 1
        if h % 2 == p % 2 == 0:
            positive[h, p, L] += 1
            continue
        # The first homogeneous degree occurs only on the initial chain.
        assert all(y - x >= 2 * h for x, y in zip(rows[L - 1 :], rows[L:]))
        R = (0,) + rows
        C = (0,) + columns

        def part(d, R=R, C=C):
            return [
                [Fraction(comb(col, k), comb(col, j)) if j - k == d else 0 for k in R]
                for j, col in zip(R, C)
            ]

        N = part(h)
        M = sub(part(2 * h), mult(N, N), Fraction(1, 2))
        assert M[2][0] < 0
        depth = 0
        while True:
            commutator = sub(mult(N, M), mult(M, N))
            if empty(commutator):
                break
            M = commutator
            depth += 1
            assert depth <= len(rows)
        assert [(i, R[i]) for i, row in enumerate(M) if row[0]] == [
            (R.index((depth + 2) * h), (depth + 2) * h)
        ]
        assert all(row[0] == 0 for row in mult(M, M))
        brackets[depth] += 1
    return stats, positive, brackets


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    from sparse_profiles_32 import pairs

    stats, positive, brackets = check()
    assert set(positive) == set(pairs)
    assert stats["total"] == 195 and stats["single"] == 122
    assert stats["multiple"] == 73 and sum(positive.values()) == 10
    assert brackets == {0: 41, 1: 9, 2: 11, 3: 2}
    print(stats)
    print(positive)
    print(brackets)
