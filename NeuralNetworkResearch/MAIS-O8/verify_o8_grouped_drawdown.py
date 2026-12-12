"""Finite checks for GROUPED-DRAWDOWN.md. Use python -B with assertions."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def norm2(x):
    return dot(x, x)


def diff(x, y):
    return tuple(a-b for a, b in zip(x, y))


def drawdown(x):
    maximum = loss = 0
    for v in x:
        maximum = max(maximum, v*v)
        loss = max(loss, maximum-v*v)
    return loss


def test_drawdown():
    # Scalar coordinate of the local comparator, oriented positively.
    tests = exits = 0
    for start, middle, end in product(range(1, 15), range(1, 15), range(-14, 15)):
        dd = drawdown((start, middle, end))
        for coeff in (0, 4*min(start, middle), 8*min(start, middle)):
            cost = coeff*(start-end)
            assert cost <= 8*dd+8*(end-middle)**2
            if end >= 0:
                assert cost <= 8*dd
            else:
                exits += 1
            tests += 1
    return tests, exits


def blocks():
    # Verify drops on all subintervals, allowing a separate budget
    # per consecutive block. Also check the original diameter comparison.
    rng = Random(997131)
    count = 0
    for _ in range(180):
        seq = [(rng.randrange(20, 30), -rng.randrange(1, 6)) for _ in range(11)]
        blocks = [(0, 2), (2, 6), (6, 10)]
        cost = 0
        for i, j in blocks:
            word = seq[i:j+1]
            d = sum(drawdown(c) for c in zip(*word))
            b2 = max(map(norm2, word))
            diam2 = max(norm2(diff(v, w)) for v, w in product(word, repeat=2))
            assert d*d <= 16*b2*diam2
            cost += d
        for pos, x in enumerate(seq):
            for y in seq[pos:]:
                assert norm2(x)-norm2(y) <= cost
                assert all(abs(a*a-b*b) <= cost+abs(norm2(x)-norm2(y))
                           for a, b in zip(x, y))
                count += 1
    return count


def orientations():
    count = 0
    for s, t, a, b, u, v in product((-1, 1), (-1, 1), range(1, 5), range(1, 5),
                                    range(1, 5), range(1, 5)):
        x, y = (s*a, -s*b), (t*u, -t*v)
        if dot(x, y) > 0:
            assert s == t
        count += 1
    return count


def separator():
    # Prescribed nonnegative residuals and activation flags are enough
    # to verify the signed separator bound. No logistic orbit is assumed.
    rng = Random(109332)
    count = 0
    for L in (4, 5, 6):
        xs = [(1, p, c) for p in range(L+1) for c in range(1, L+1) if p != c]
        for orient in (1, -1):
            sig = orient, -orient
            for trial in range(40):
                motion = [[Q(0)]*3 for _ in sig]
                direct = Q(0)
                eta = Q(1, 1000)
                for k in range(10):
                    ab = rng.choice(((3, 4), (4, 3)))
                    j = int(ab[1] > ab[0])
                    l = 1-j
                    h = rng.randrange(len(xs))
                    x = xs[h]
                    y = 1 if x[2] > x[1] else -1
                    residual = Q(rng.randrange(1, 20), 20)
                    active = rng.choice(((0, 1), (1, 1), (1, 0)))
                    for m in (0, 1):
                        for i in range(3):
                            motion[m][i] += eta*sig[m]*ab[m]*residual*y*x[i]*active[m]
                    direct += eta*residual*(25*active[j]+5*ab[l]*active[l])
                    net = sum(sig[m]*dot((0, -1, 1), motion[m]) for m in (0, 1))
                    assert direct**2 <= 2*25*net**2
                    assert direct**2 <= 4*25*2*sum(map(norm2, motion))
                    count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("drawdowns, adverse exits", test_drawdown())
    print("block comparisons", blocks())
    print("quadrants", orientations())
    print("separator comparisons", separator())
