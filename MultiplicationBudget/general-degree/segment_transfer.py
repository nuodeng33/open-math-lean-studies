"""Exact arithmetic for SEGMENT-TRANSFER. No search over programs.

The fixed rank tests in transfer_front.py are shared with TRANSFER-FRONT.
The endpoint comparisons and the scaled scheduling tests use only integers
and fractions. The finite scheduling tests supplement the asymptotic proof.
"""

from fractions import Fraction as Q
from itertools import pairwise
from math import isqrt

from transfer_front import TABLE, shape

if not __debug__:
    raise RuntimeError("Enable assertions")


def endpoint_tests():
    left = Q(2, 9)
    for row in TABLE:
        w, d, total, sizes = shape(row)
        right = Q(d[6], 64 * w[6])
        assert left < right
        assert sum(sizes) == total
        assert 64 * left * sum(w) / d[6] > 3
        assert 64 * left * (d[6] - 2 * sum(w)) / d[6] > 6
        assert 2 * sum((64 * left * x / d[6]) ** 2 for x in w) > 5
        for z in (left, right):
            # log2 z must be smaller than h. Round h down to a multiple of 1/10000.
            h = 1 - Q(61, 100) - sum((1 - 64 * z * x / d[6]) ** 2 for x in w)
            j = int((h * 10000) // 1)
            assert z.numerator**10000 << max(0, -j) < z.denominator**10000 << max(j, 0)
        print("profile", w, "interval", left, right, "remainder > 61/100")
        left = right
    assert left == Q(4, 9)


def ceildiv(a, b):
    return -((-a) // b)


def schedule(m):
    """Check uniform inequalities for all row numbers without instantiating them."""
    T = m.bit_length() - 1
    nu = isqrt(T)
    r = (ceildiv(9 * m * T * nu, 8 * (nu + 8)) - 1).bit_length()
    D = Q(m * T * nu, 2 ** (r + 1) * (nu + 8))
    assert Q(2, 9) < D <= Q(4, 9)
    k = (T**4 - 1).bit_length()
    q = 2**k
    assert T**4 <= q < 2 * T**4
    G = q**3
    S = 2 * q**6
    row = next(row for row in TABLE if D <= Q(row[2], 64 * row[1]))
    w, d, total, sizes = shape(row)
    u = w[6]
    J = int(S * 64 * D // d[6])
    h = r - k
    assert 0 < J and u * J <= S and h > 7
    # U+a classes of M copies.
    cells = J * sum(w) + (r - 6) * S
    M = m * (nu * T * T - 1) // (nu * T * T * (cells + S))
    assert M > 0
    M0 = J * M
    a = S * M
    a0 = w[0] * M0
    n = sum(w) * M0
    n7 = n
    assert a <= n7 and 2 * n7 + a <= d[6] * M0
    U = cells * M
    assert U + a <= m - Q(m, nu * T * T) < U + a + cells + S
    main_add = 0
    short_widths = []
    for s in range(7, r + 1):
        e = 2 * n + a
        assert e <= d[6] * M0 * 2 ** (s - 7)
        if s <= h:
            main_add += e
        else:
            short_widths.append(e)
        n += a
    assert n == U and len(short_widths) == k
    base = total * M0 * M0 + (a - u * M0) * n7
    actual = base + a * (main_add + sum(short_widths))
    free = a * U
    assert actual == U * U + sum((a - v * M0) * v * M0 for v in w)
    max_main = max(max(sizes) * M0, n7) + main_add
    min_main = min(min(sizes) * M0, n7) + main_add
    W = max_main + sum(short_widths)
    L = M * ceildiv(actual, G * M * M) + W
    assert L % M == 0 and min_main > 0
    assert actual < G * M * L <= actual + G * M * (W + M)
    capacity = d[6] * M0 * 2 ** (r - 6)
    bh = capacity // q
    assert capacity == bh * q
    grid = free + G * M * L
    R = grid + a0 * ceildiv(4 * bh, a0)
    # Slopes, strict spare room for rounding, loads, and terminal shifts.
    assert 2 * (q - 1) * (capacity - bh) < q * actual
    assert (q - 1) * G * M * L * bh + 2 * M * L * q * actual <= q * actual * bh
    assert 2 * sum(short_widths) < min_main
    assert M * L < bh and W <= bh
    assert free + 2 * capacity < R
    assert U * (a // M) <= R // 2
    assert 2 * capacity + 4 * M * L < R
    assert a0 * ceildiv(4 * bh, a0) < 5 * bh
    return TABLE.index(row), u * J < S


def pack(widths, short, heights, rows, M, capacity, shrink):
    """Small explicit test of the packing only, independent of circuit ranks."""
    assert len(heights) == len(short) + 1
    assert all(x == 2 * y for x, y in pairwise(heights))
    total = M * sum(x + sum(short) for x in widths)
    L = M * ceildiv(total, rows * M * M) + max(widths) + sum(short)
    rho = [(1 - shrink) * Q(d - heights[-1], total) for d in heights]
    assert max(rho) < Q(1, 2)
    buckets = [[] for _ in range(rows)]
    free = [L] * rows
    i = 0
    for y in reversed(range(rows)):
        order = [int((1 - r) * y) for r in rho]
        while i < len(widths):
            pieces = [*short, widths[i]]
            required = sum(s for t, s in zip(order, pieces) if t == y)
            if free[y] < required:
                break
            for j, (t, w) in enumerate(zip(order, pieces)):
                buckets[t].append((j, i, w))
                free[t] -= w
                assert free[t] >= 0
            i += 1
    assert i == len(widths)
    starts = [[None] * len(heights) for _ in widths]
    for y, label in enumerate(buckets):
        p = 0
        for j, i, w in sorted(label):
            starts[i][j] = y * L * M + p
            p += w
        assert p + free[y] == L
    assert M * sum(free) == M * L * rows - total
    assert sum(free) <= (max(widths) + sum(short) + M) * rows
    for z in starts:
        for j, (p, t) in enumerate(pairwise(z)):
            assert short[j] <= t - p <= heights[j + 1]
        assert z[0] + (M - 1) * L + heights[0] <= capacity
    print(
        "explicit packing:",
        len(widths),
        "chunks,",
        rows,
        "rows,",
        M,
        "copies, gap",
        M * sum(free),
    )


if __name__ == "__main__":
    endpoint_tests()
    cases = set()
    for t in (512, 768, 1024, 1536, 2048, 4096):
        for j in range(16, 32):
            cases.add(schedule(j << (t - 4)))
    assert {i for i, _ in cases} == set(range(8))
    print("96 aggregate schedules, all eight cases")
    # Moderately sized illustrative instances for the separate packing calculation.
    for M, g in ((3, 128), (4, 256)):
        widths = [M * (1500 + (37 * j) % 17) for j in range(40 * g)]
        short = [M * j for j in (24, 22, 20)]
        B = M * sum(x + sum(short) for x in widths)
        top = 8 * (B // 20)
        pack(widths, short, [top >> j for j in range(4)], g, M, 2 * B, Q(2, 5))
    print("PASS")
