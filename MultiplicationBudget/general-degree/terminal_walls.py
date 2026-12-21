"""Terminal dimensions for all dominant MF-25 words at 32, 44 and 56."""

from collections import Counter

from eight_flags import HALF, PLANE, ROOT
from synthesize import dp, histories, root_gap

if not __debug__:
    raise RuntimeError("enable assertions")


def words(m, n):
    paths = [
        p
        for row in dp.scan({m: n}, 45000, verbose=False)
        for p in histories(row)
        if not root_gap(p, n)
    ]
    if m == 8:
        assert len(paths) == 57
        paths = [p for i, p in enumerate(paths, 1) if i not in ROOT | PLANE | HALF]
    assert len(paths) == {6: 3, 7: 1, 8: 32}[m]
    return paths


def terminal(m, n, path):
    D = (1,)
    total = 0
    for j, (a, b, z) in enumerate(path):
        (loss,) = (
            loss for i, k, h, loss in dp.children(D, 0, 9) if (i, k, h) == (a, b, z)
        )
        if j == m - 1:
            assert z == a + b == n and max(D) < n - 1 and min(a, b) >= 8
            assert {1, 2, 4} <= set(D) and 3 not in D
            I = [d for d in D if d < a]
            J = [d for d in D if d < b]
            assert len(I) + len(J) == 2 * j - loss
            assert max(I) + b <= n - 2 and max(J) + a <= n - 2
            assert total + len(I) + len(J) + (m + 1) == n
            df = m + 1 + sum(a + d not in D for d in J)
            dg = m + 1 + sum(b + d not in D for d in I)
            return df, dg
        total += 2 * j - loss
        D = tuple(sorted((*D, z), reverse=True))
    raise AssertionError("no terminal")


if __name__ == "__main__":
    for m, n in [(6, 32), (7, 44), (8, 56)]:
        counts = Counter(terminal(m, n, p) for p in words(m, n))
        print(n, "pairs of affine dimensions", sorted(counts.items()))
        assert min(min(k) for k in counts) == {6: 10, 7: 13, 8: 12}[m]
    print("PASS")
