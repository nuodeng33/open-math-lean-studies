"""Check the two translation quintics by centered polynomial coefficients.

Exact arbitrary-precision integers and fractions. Run with assertions enabled.
"""

from fractions import Fraction as Q
from math import comb

if not __debug__:
    raise RuntimeError("enable assertions")


def log_head(f):
    # f is monic with coefficients in increasing order.
    n = len(f) - 1
    assert f[-1] == 1
    t = -Q(f[-2], n)

    def centered(j):
        return sum(
            f[i] * comb(i, n - j) * t ** (i - (n - j)) for i in range(n - j, n + 1)
        )

    assert centered(1) == 0
    return centered(2), centered(3), centered(5) - centered(2) * centered(3)


def test(i, j):
    r = 12 * i - 4
    n = 12 * j - 4
    k = n - r
    c = Q(j, j - i)
    cp = Q(i, j - i)
    # Ordinary division of (1+X)^n by X^k forgets just the first k rows.
    x = log_head([comb(n, m) for m in range(k, n + 1)])
    z = log_head([0] * k + [comb(r, m) for m in range(r + 1)])
    assert list(x) == [
        Q(k * n * (n ** (m - 1) - k ** (m - 1)), m * r**m) for m in (2, 3, 5)
    ]
    assert list(z) == [
        Q(k * (-r) ** m + r * k**m, m * n**m) * (-1) ** (m + 1) for m in (2, 3, 5)
    ]
    a = c * k * n * r / 6 - Q(n**2 + k**2, 5)
    b = cp * k * r * n / 6 - Q(r**2 + k**2, 5)
    high = c * (c * x[0] * x[1] - x[2])
    low = cp * (cp * z[0] * z[1] + z[2])
    assert high == c * k * n * (n + k) / r**4 * a > 0
    assert low == cp * k * r * (r - k) / n**4 * b > 0
    print((r, n), "parentheses", a, b, "quintic coefficients", high, low)


if __name__ == "__main__":
    for pair in [(3, 4), (4, 5), (3, 5)]:
        test(*pair)
    print("PASS: both leading signs are positive in all three comparisons")
