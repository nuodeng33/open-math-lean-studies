"""Exact finite inequalities for CLIPPED-GATE-DRAWDOWNS.md."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def clip(x, h):
    return max(-h, min(x, h))


def dd(values):
    high, result = values[0], 0
    for x in values:
        high = max(high, x)
        result = max(result, high - x)
    return result


def nested():
    count = 0
    for x, y, z in product(range(-5, 6), repeat=3):
        for sign in (-1, 1):
            for h, small in ((4, 3), (3, 1), (2, 2), (5, 1)):
                v = [sign * clip(t, h) for t in (x, y, z)]
                u = [sign * clip(t, small) for t in (x, y, z)]
                assert dd(v) <= abs(x-y)+abs(y-z)
                assert dd(u) <= dd(v)
                assert dd(u[1:]) <= dd(v) and dd(u[:2]) <= dd(v)
                count += 1
    return count


def two_visits():
    # End heights need only be small. Try every deletion pattern, group
    # consecutive deleted steps and permit arbitrary excursions past the clip.
    count = interior = 0
    for a, b, c in product((-8, -4, -2, 0, 1, 2, 4, 8), repeat=3):
        for signs, mask in product((-1, 1), range(16)):
            path = [signs*t for t in (1, a, b, c, 1)]
            f = [clip(t, 4) for t in path]
            deleted = variation = net = k = 0
            while k < 4:
                if mask & (1 << k):
                    start = k
                    while k < 4 and mask & (1 << k):
                        k += 1
                    deleted += dd(f[start:k+1])
                else:
                    change = path[k+1]-path[k]
                    net += change
                    variation += abs(change)
                    k += 1
            bound = 1 + deleted + variation
            assert max(map(abs, f)) <= bound
            if bound < 4:
                assert f == path and net <= deleted
                interior += 1
            count += 1
    assert interior and interior < count
    return count, interior


def bootstrap():
    # Synthetic binding constraint in normalized units. Large ratios and
    # diminishing residuals test the stop including its entering step.
    rng = Random(53184)
    cases = stops = 0
    for exponent in (3, 8, 24, 64):
        for _ in range(120):
            zeta = Q(rng.randint(1, 5), 2)
            alpha = Q(1, 2**exponent)
            weak0 = zeta/alpha
            B = 3
            weak, variation, paid = weak0, Q(0), Q(0)
            for _ in range(12):
                assert abs(weak-weak0) <= B*variation
                assert weak0/2 < weak < 2*weak0
                rhs = zeta*Q(rng.randint(4, 16), 16)
                r = (rhs/weak)*Q(rng.randint(9, 12), 8)
                assert r*weak > rhs and alpha <= 8*r
                residual = Q(rng.randint(1, 5), 5)
                duration = rng.choice((Q(1, 64), Q(1, 8), Q(1), Q(8)))
                if rng.randrange(2):
                    length = B*duration*r*residual
                    paid += 8*B*duration*r*r*residual
                else:
                    length = duration
                    paid += alpha*duration
                variation += length
                weak += rng.choice((-1, 1))*B*length
                assert alpha*variation <= paid
                cases += 1
                if alpha*variation >= zeta/(2*B):
                    assert paid >= zeta/(2*B)
                    stops += 1
                    break
    assert 0 < stops < cases
    return cases, stops


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("nested drawdowns", nested())
    print("two visits, inside the clip", two_visits())
    print("binding comparisons, entering steps", bootstrap())
