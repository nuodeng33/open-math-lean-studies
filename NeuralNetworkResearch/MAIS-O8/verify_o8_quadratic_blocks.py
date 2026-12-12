"""Rational finite replays for QUADRATIC-BLOCK-COST.md.

Use Python with assertions. No infinite trajectory, compactness argument,
threshold choice or classifier verdict is inferred from these tests.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random


def positive(x):
    return max(0, x)


def floor_square(x, a):
    return a*a + positive(abs(x) - a)**2


def drawdown(values):
    peak = loss = 0
    for x in values:
        peak = max(peak, x*x)
        loss = max(loss, peak - x*x)
    return loss


def total_variation(values):
    return sum(abs(x-y) for x, y in zip(values, values[1:]))


def test_floor():
    # Includes crossings in either direction and jumps through zero.
    count = crossings = 0
    for a, x, y in product(range(9), range(-30, 31), range(-30, 31)):
        p = floor_square(x, a)
        q = floor_square(y, a)
        assert 2*p >= x*x
        assert p <= (abs(x)+a)**2
        assert positive(q-p) <= positive(y*y-x*x)
        assert positive(q-p) <= 2*(abs(x) > a)*positive(x*(y-x)) + (y-x)**2
        if abs(x) <= a < abs(y):
            crossings += 1
        count += 1
    return count, crossings


def test_deleted():
    # Allow adjacent and singleton blocks. No assumptions on sizes or signs
    # of readout jumps are needed for the endpoint and reset inequalities.
    rng = Random(20261213)
    blocks = ranges = 0
    for _ in range(1200):
        n = 25
        strong = [rng.randint(1, 80) for _ in range(n+1)]
        weak = [rng.randint(-20, 20) for _ in range(n+1)]
        radial = [s*s+w*w for s, w in zip(strong, weak)]
        a = rng.randint(0, 12)
        p = [floor_square(w, a) for w in weak]
        h2 = p[:]
        x = 0
        bound = 0
        while x < n:
            if rng.randrange(4) == 0:
                bound += positive(p[x+1]-p[x])
                x += 1
                continue
            y = min(x+rng.randint(1, 8), n)
            dd = drawdown(weak[x:y+1]) + drawdown(strong[x:y+1])
            for j in range(x, y):
                h2[j] = min(p[x:j+1])
            assert positive(p[y]-p[x]) <= radial[y]-radial[x]+dd
            rise = sum(positive(h2[k+1]-h2[k]) for k in range(x, y))
            assert rise == positive(h2[y]-h2[y-1])
            assert rise <= positive(p[y]-p[x]) + dd
            bound += radial[y]-radial[x]+2*dd
            blocks += 1
            x = y
        assert total_variation(h2) <= h2[0]+2*bound
        assert all(0 <= h <= value for h, value in zip(h2, p))
        ranges += 1
    return blocks, ranges


def test_amplitude_windows():
    # Factor-two ranges with exact boundary cases and scales skipped.
    # Units are chosen so that all lengths and scales are integers.
    rng = Random(83834)
    count = skips = full = 0
    eta = Q(1, 16)
    c0 = 2
    for _ in range(500):
        n = 96
        h = [32 << rng.randrange(8)]
        for k in range(1, n):
            h.append(rng.choice([h[-1]]*5 + [32 << rng.randrange(8)]))
        mass = [rng.randrange(k//8+1) for k in h]
        assert all(m <= c0*eta*k for m, k in zip(mass, h))
        a = 0
        sum_starts = 0
        unpaid = 0
        while a < n:
            H = h[a]
            sum_starts += H*H
            b = a
            current = cost = 0
            while b < n and 2*h[b] >= H and h[b] <= 2*H:
                current += mass[b]
                cost += h[b]*mass[b]
                if current >= H:
                    assert H <= current <= H*(1+2*c0*eta)
                    assert cost <= 2*H*H*(1+2*c0*eta)
                    full += 1
                    current = cost = 0
                b += 1
            assert cost <= 2*H*H
            unpaid += cost
            if b < n:
                assert 3*h[b]**2 <= 4*abs(h[b]**2-H**2)
                if h[b] >= 8*H or H >= 8*h[b]:
                    skips += 1
            count += 1
            a = b
        assert 3*sum_starts <= 3*h[0]**2 + 4*total_variation([k*k for k in h])
        assert unpaid <= 2*sum_starts
    return count, skips, full


def test_anchor():
    # Binding and nonbinding wrong gates at an anchor with hinge allowance.
    # Both endpoint heights and the strong readout can vary by a factor two.
    count = 0
    for scale, ratio, factor, strong, b_j, b_l in product(
            (8, 16, 256), (1, 2, 5), (0, Q(1, 4), Q(1, 2)),
            (Q(1, 2), 1, 2), (Q(1, 2), 1, 2), (Q(1, 2), 1, 2)):
        numerator = 3
        denom = scale * numerator
        alpha = Q(numerator, denom)*(1-factor)
        # Current strong product divided by current weak height.
        current = Q(numerator, denom*ratio)*strong*b_j/b_l
        assert current <= 16*alpha
        if ratio == 1:
            assert alpha <= 8*current
        assert alpha*(denom*ratio) >= Q(numerator, 2)
        if ratio == 1:
            h2 = floor_square(current, 32*alpha)
            assert h2 <= (257*current)**2
        count += 1
    return count


def test_weak_work():
    # Test all weak signs. Strong and weak gate heights here include
    # absolute readout factors. Cases distinguish strong labels, old wrong
    # heights subject to (9), and newly opened wrong heights.
    count = 0
    for strong_sign, weak_sign, y, u, v in product(
            (-1, 1), (-1, 1), (-1, 1), range(41), range(41)):
        weak = y*weak_sign*v
        margin = y*strong_sign*u + weak
        if y == strong_sign:
            assert positive(weak) <= positive(margin)
        else:
            assert positive(weak) <= positive(margin) + u
            if 2*u <= v:
                assert positive(weak) <= 2*positive(margin)
        count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("floor tests and upward crossings", test_floor())
    print("deleted blocks and paths", test_deleted())
    print("amplitude ranges, skips and full windows", test_amplitude_windows())
    print("anchor comparisons", test_anchor())
    print("weak work comparisons", test_weak_work())
