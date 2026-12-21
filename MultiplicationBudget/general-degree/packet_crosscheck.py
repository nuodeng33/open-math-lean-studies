"""Independent dyadic enclosures of the signed real subset counts.

This pass pairs the real roots at the start. It uses Arb cosine
enclosures and an alternating split, independent of cyclic_packets.
Run with assertions enabled.
"""

from bisect import bisect_left
from math import comb, gcd

from flint import arb, ctx

ctx.prec = 192


def counts(r, k, j, expected):
    n = r - j
    assert j % 2 == 1 and k % 2 == 0
    weights = (
        [arb(1)]
        + [2 * (arb(2 * i) / n).cos_pi() for i in range(1, (n + 1) // 2)]
        + [arb(0)] * ((j - 1) // 2)
    )
    assert len(weights) == r // 2
    Q = 2**130
    vals = [int((v * Q).mid().floor().unique_fmpz()) for v in weights]
    assert all(abs(v * Q - z) < 2 for v, z in zip(weights, vals))

    def sums(items):
        arr = [[] for _ in range(len(items) + 1)]
        arr[0] = [0]
        for z in items:
            for i in range(len(arr) - 2, -1, -1):
                arr[i + 1].extend([c + z for c in arr[i]])
        return list(map(sorted, arr))

    x, y = sums(vals[::2]), sums(vals[1::2])
    pos = neg = 0
    low = 2 * Q
    for a, aa in enumerate(x):
        b = k // 2 - a
        if b < 0 or b >= len(y):
            continue
        bb = y[b]
        for s in aa:
            u = bisect_left(bb, -s)
            if u > 0:
                low = min(low, -s - bb[u - 1])
            if u < len(bb):
                low = min(low, s + bb[u])
            pos += len(bb) - u
            neg += u
    assert low > r and pos + neg == comb(r // 2, k // 2)
    assert neg - pos == expected
    assert (low - r) * 10**9 > Q
    print(r, k, j, "degree", neg - pos, "minimum absolute sum > 1e-9")


def unordered(a, j, expected):
    n = 2 * a
    assert gcd(n, j) == 1 and a >= 4 and a % 2 == 0
    fixed = comb(a // 2, a // 4) // 2 if a % 4 == 0 else 0
    assert (fixed % 2) == int((a & (a - 1)) == 0) == expected
    print(
        n,
        a,
        j,
        "reflection-fixed unordered selections without interchange",
        fixed,
        "parity",
        expected,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for r, k, j, degree in [
        (32, 8, 1, -4),
        (32, 12, 1, -18),
        (32, 16, 1, 0),
        (44, 20, 1, -182),
        (56, 24, 1, -8703),
        (32, 8, 3, -2),
        (32, 12, 3, -20),
        (32, 16, 3, 0),
        (44, 8, 3, -9),
        (44, 12, 3, -115),
        (44, 20, 3, -186),
        (56, 8, 3, -13),
        (56, 12, 3, -532),
        (56, 20, 3, -8182),
        (56, 24, 3, -9445),
        (56, 28, 3, 0),
    ]:
        counts(r, k, j, degree)
    for a, j, expected in [(16, 1, 1), (16, 3, 1), (28, 3, 0)]:
        unordered(a, j, expected)
