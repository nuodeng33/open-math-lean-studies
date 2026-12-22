"""Exact power-sum determinants on cyclotomic root clusters of a single binomial."""

from functools import lru_cache
from itertools import combinations

import sympy as sp

x = sp.Symbol("x")


def verify(r, n):
    k = n - r
    assert k % 4 == 0
    small = [
        t for j in range(k // 4) for i in (2 * j + 1,) for t in (i, -i, n + i, n - i)
    ]
    assert len({t % (2 * n) for t in small}) == k
    cyc = sp.cyclotomic_poly(2 * n, x, polys=True)

    @lru_cache(None)
    def power(i):
        # Full sum over X^n+1 followed by deletion of the degree-k factor.
        a = sum(x ** ((t * i) % (2 * n)) for t in small)
        b = n * (-1) ** (i // n) if i % n == 0 else 0
        v = sp.Poly(b - a, x).rem(cyc)
        # Second calculation directly on the complementary list.
        rest = set(range(1, 2 * n, 2)) - {t % (2 * n) for t in small}
        assert v == sp.Poly(sum(x ** ((i * t) % (2 * n)) for t in rest), x).rem(cyc)
        return v

    def a(j, d):
        return (r * power(j + d) - power(d - 1) * power(j + 1)).rem(cyc)

    assert not a(1, 3).is_zero
    rows = []
    for j in range(3, n - 2, 2):
        b = (a(1, 3) * a(j, 5) - a(j, 3) * a(1, 5)).rem(cyc)
        assert not b.is_zero
        rows.append(j)
    print(
        f"degree {n} minus {k} = {r}: {len(rows)} nonzero determinants, j={rows[0]},...,{rows[-1]} odd"
    )


if __name__ == "__main__":
    for r, n in combinations([32, 44, 56], 2):
        verify(r, n)
