"""Exact finite differences at the first available translation order."""

from itertools import combinations
from math import comb

from flint import fmpz_mat

for n, r in combinations((32, 44, 56), 2):
    k = r - n
    delta = fmpz_mat(
        [
            [(-1) ** (i - 3) * comb(j - 3, i - 3) for i in range(3, n + 1)]
            for j in range(k + 4, r + 1)
        ]
    )
    special = fmpz_mat([[comb(r - i, k)] for i in range(3, n + 1)])
    assert delta.rank() == n - 3 and (delta * special).is_zero()
    for j in range(3, r + 1):
        for a in range(3, min(j, n) + 1):
            c = sum(
                (-1) ** (i - a) * comb(j, i) * comb(i, a) * comb(r - i, k)
                for i in range(a, j + 1)
            )
            if j - a > k:
                assert c == 0
            if j - a == k:
                assert c != 0
    print(f"{r}->{n}: difference rank {delta.rank()}, dimension {n - 2}, order {2 * k}")
