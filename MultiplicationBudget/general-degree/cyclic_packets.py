"""Certified packet counts for X^m(X^p-1), p odd.

Only integer arithmetic. For 2cos(2*pi/p), use a sign bracket in
the elementary recurrence C_j(x)=x C_{j-1}(x)-C_{j-2}(x).
"""

from bisect import bisect_left
from math import comb


def root(p, prec):
    scale = 1 << prec

    def value(x):
        a = 2
        b = x
        f = scale + b
        for _ in range(2, (p + 1) // 2):
            a, b = b, x * b - scale**2 * a
            f = f * scale + b
        return f

    lo = 2 * scale - (40 * scale // p**2 + 1)
    hi = 2 * scale
    assert value(lo) < 0 < value(hi)
    while hi - lo > 1:
        x = (hi + lo) // 2
        if value(x) < 0:
            lo = x
        else:
            hi = x
    assert value(lo) < 0 < value(hi)
    return lo, hi


def pairs(p, prec):
    scale = 1 << prec
    x, _ = root(p, prec)
    a, b = 2, x
    c = [x]
    for j in range(2, (p + 1) // 2):
        a, b = b, x * b - scale**2 * a
        c.append(b >> (prec * (j - 1)))
    return c


def halves(data):
    sums = [[] for _ in range(len(data) + 1)]
    sums[0] = [0]
    for i, x in enumerate(data):
        for j in range(i, -1, -1):
            sums[j + 1].extend(s + x for s in sums[j])
    for row in sums:
        row.sort()
    return sums


def signed(m, a, j=3, prec=72):
    p = m - j
    assert p > a > j and p >= 7 and p % 2 == 1 and a % 2 == 0
    inner = (j - 1) // 2
    c = pairs(p, prec)
    l = len(c) // 2
    left = halves(c[:l])
    right = halves(c[l:])
    err = sum(j * j + 1 for j in range(1, len(c) + 1))
    pos, neg = 0, 0
    for r in range(2):
        for i in range(inner + 1):
            q = a // 2 - r - i
            count = 0
            for idx, row in enumerate(left):
                if 0 <= q - idx < len(right):
                    other = right[q - idx]
                    for v in row:
                        threshold = -(r << prec) - v
                        k = bisect_left(other, threshold - err)
                        assert k == len(other) or other[k] > threshold + err
                        count += k
            pos += count * comb(inner, i)
            neg += (comb(len(c), q) - count) * comb(inner, i)
    assert pos + neg == comb(m // 2, a // 2)
    print(m, a, j, "positive", pos, "negative", neg, "degree", pos - neg)
    return pos - neg


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for n, a in [(32, 8), (32, 12), (44, 20), (56, 24)]:
        signed(n, a, 1)
    for n, a in [
        (56, 24),
        (44, 20),
        (56, 20),
        (56, 12),
        (56, 8),
        (56, 28),
        (44, 12),
        (44, 8),
        (32, 16),
        (32, 12),
        (32, 8),
    ]:
        signed(n, a)
