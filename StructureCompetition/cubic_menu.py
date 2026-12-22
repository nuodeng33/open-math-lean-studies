"""Exact least-size cubic menu at rational data for Schatten 1 or 2.

python -B cubic_menu.py n t b tolerance
Example: python -B cubic_menu.py 4000 2 1/64 1/100
The coefficient convention is b=2*a**3. No floating decisions.
"""

from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, lcm


def sign(x):
    return (x > 0) - (x < 0)


def radical_sign(terms):
    """Sign of a sum of rational multiples of positive integer square roots."""
    # Combine equal square classes without integer factorization.
    grouped = {}
    for c, r in terms:
        if not c:
            continue
        for v in grouped:
            a = isqrt(v * r)
            if a * a == v * r:
                grouped[v] += c * Q(a, v)
                break
        else:
            grouped[r] = c
    if not any(grouped.values()):
        return 0
    # Distinct square classes give independent roots over Q.
    den = lcm(*(q.denominator for q in grouped.values()))
    coeff = [(int(c * den), r) for r, c in grouped.items() if c]
    bits = 16
    while True:
        lo = hi = 0
        for c, r in coeff:
            num = r << (2 * bits)
            a = isqrt(num)
            extra = int(a * a != num)
            lo += c * a + min(c, 0) * extra
            hi += c * a + max(c, 0) * extra
        if lo > 0:
            return 1
        if hi < 0:
            return -1
        bits *= 2


def last_true(lo, hi, test):
    """Last true in a nonempty initial segment, with test(lo) known."""
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if test(mid):
            lo = mid
        else:
            hi = mid - 1
    return lo


class Cubic:
    def __init__(self, n, t, b, w):
        b, w = Q(b), Q(w)
        if not (n >= 1 and t in (1, 2) and b > 0 and w >= 0):
            raise ValueError("Require n>=1, t=1 or 2, b>0 and w>=0")
        self.n = n
        self.t = t
        self.b = b
        self.w = w
        self.mass = lru_cache(8192)(self._mass)

    def exact_cover(self):
        x = self.b ** (-self.t)
        N = min(self.n, (x.numerator - 1) // x.denominator)
        g = self.n - N + 1
        return range(g - 1, self.n + 1, g)

    def _mass(self, p, u):
        b, w = self.b, self.w
        if self.t == 1:
            return (((p + u) * (b + w / u), 1),)
        return (((p + u) * (b * b + w * w / u), 1), (2 * b * w * Q(p + u, u), u))

    @staticmethod
    def cmp(left, right=((Q(1), 1),)):
        return radical_sign((*left, *[(-c, r) for c, r in right]))

    def first_min(self, lo, hi, cost):
        while lo < hi:
            m = (lo + hi) // 2
            if self.cmp(cost(m), cost(m + 1)) <= 0:
                hi = m
            else:
                lo = m + 1
        return lo

    def end(self, p):
        if p == self.n:
            return True
        u = self.first_min(1, self.n - p, lambda i: self.mass(p, i))
        return self.cmp(self.mass(p, u)) >= 0

    def edge(self, p, q):
        g = q - p
        if g < 2:
            return True
        s = self.n - q
        u = self.first_min(1, g - 1, lambda i: self.mass(p, i))
        v = self.first_min(1, g - 1, lambda i: self.mass(s, i))
        if u + v > g:
            u = self.first_min(
                g - v, u, lambda i: self.mass(p, i) + self.mass(s, g - i)
            )
            v = g - u
        return self.cmp(self.mass(p, u) + self.mass(s, v)) >= 0

    def menu(self, limit=None):
        """Return selected counts or None if limit is insufficient."""
        if self.w == 0:
            counts = self.exact_cover()
            return counts if limit is None or len(counts) <= limit else None
        a = last_true(0, self.n, lambda x: self.end(self.n - x))
        out = [a]
        while a < self.n - out[0]:
            if limit is not None and len(out) >= limit:
                return None
            a = last_true(a + 1, self.n, lambda x, p=a: self.edge(p, x))
            out.append(a)
        return out if limit is None or len(out) <= limit else None


def main():
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("t", type=int)
    parser.add_argument("b", type=Q)
    parser.add_argument("tolerance", type=Q)
    args = parser.parse_args()
    game = Cubic(args.n, args.t, args.b, args.tolerance)
    counts = game.menu()
    print("minimum count", len(counts))
    print(
        "positions", counts if isinstance(counts, range) else " ".join(map(str, counts))
    )


if __name__ == "__main__":
    main()
