"""Independent finite checks for CUBIC-TRANSITION and repeated cut labels.

Run with Python 3.10 or later. No Lean objects or other project code are used.
"""

from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, pairwise, product


def end(n, g, b):
    """Largest nonnegative one-sided error for t = 1."""
    a, d = b.as_integer_ratio()
    best = F(0)
    for u in range(1, g + 1):
        h = n - g + u
        best = max(best, F((d - a*h)*u, d*h))
    return best


def gap(n, p, q, b):
    """Largest nonnegative two-sided error for t = 1, allowing unused slots."""
    a, d = b.as_integer_ratio()
    best = F(0)
    for u in range(1, q - p):
        for v in range(1, q - p - u + 1):
            h, j = p + u, n - q + v
            best = max(best, F((d - a*(h+j))*u*v, d*(h*v + j*u)))
    return best


def heights(n, k):
    for zeta in (F(0), F(1, 4), F(1, 2), F(3, 4)):
        yield "fixed", zeta / n
    for i in range(-4, 4):
        zeta = 1 + F(i, 2*k)
        if zeta > 0:
            yield "critical", zeta / n


def finite_cases():
    cases = {"fixed": 0, "critical": 0}
    menus = covered = high = equal = 0
    log = sha256()
    for n in range(1, 10):
        points = range(n + 1)
        for k in range(1, n + 2):
            for regime, b in heights(n, k):
                cases[regime] += 1
                ends = [end(n, g, b) for g in points]
                gaps = {(p, q): gap(n, p, q, b) for p, q in combinations(points, 2)}

                # Direct minimization over the nonempty subsets of size at most k.
                brute = None
                for r in range(1, k + 1):
                    for T in combinations(points, r):
                        menus += 1
                        cost = max(ends[T[0]], ends[n - T[-1]],
                                   *(gaps[e] for e in pairwise(T)))
                        if brute is None or cost < brute:
                            brute = cost

                # Independent minimax recurrence for paths ending at each count.
                prev = dict(enumerate(ends))
                dynamic = min(max(x, ends[n - p]) for p, x in prev.items())
                for r in range(2, k + 1):
                    prev = {q: min(max(x, gaps[p, q]) for p, x in prev.items() if p < q)
                            for q in range(r - 1, n + 1)}
                    dynamic = min(dynamic, *(max(x, ends[n - p]) for p, x in prev.items()))

                m = max(i for i in points if i*b < 1)
                zero = m // (n - m + 1) + 1 <= k
                at_least = n*b >= 1 + F(1, k)
                if dynamic != brute or (brute == 0) != zero or (at_least and not zero):
                    raise ValueError((n, k, b, brute, dynamic, zero))
                covered += zero
                high += at_least
                equal += n*b == 1 + F(1, k)
                log.update(f"{n} {k} {regime} {b} {brute}\n".encode("ascii"))
    print("finite", cases, "menus", menus, "covered", covered, "high", high,
          "equal", equal, "covered below threshold", covered - high)
    print("finite sha256", log.hexdigest())


def edge_cases():
    # Central gap, wall gap and a middle edge touching the wall.
    for k in (8, 32, 128, 256):
        n, g = k*k, k
        p = (n - g) // 2
        for alpha in (-2, -1, 0, F(1, 2), 1, None):
            if alpha is None:
                b, scale = F(1, 2*n), k
            else:
                b, scale = (1 + F(alpha, k)) / n, k*k
            mid = scale * gap(n, p, p + g, b)
            wall = scale * end(n, g, b)
            touch = scale * gap(n, 0, g, b)
            if mid * 2 != wall or touch > wall:
                raise ValueError((k, alpha, mid, wall, touch))
            print("edge", k, alpha if alpha is not None else "fixed", mid, wall, touch)


def duplicate_cases():
    # All maps from r selected indices to 0, ..., 4, with repetitions.
    maps = tests = repeated = 0
    for r in range(1, 8):
        for labels in product(range(5), repeat=r):
            maps += 1
            distinct = set(labels)
            m = len(distinct)
            repeated += m < r
            for j in range(-1, 5):
                x = sum(i <= j for i in distinct)
                y = sum(i <= j for i in labels)
                # |x/m - y/r| <= 1 - m/r after clearing positive denominators.
                if abs(x*r - y*m) > m*(r-m):
                    raise ValueError((labels, j, x, y))
                tests += 1
    print("label maps", maps, "with repeats", repeated, "CDF tests", tests)


if __name__ == "__main__":
    finite_cases()
    edge_cases()
    duplicate_cases()
