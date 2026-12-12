"""Exact finite replay for REPEATED-HIGH-EXCURSIONS.md.

The words consist of integer radii and mock nonnegative local costs.
They check the combinatorics only. The analytic consequences of small
budgets (existence of a last cover and a lower bound on motion) are
separate hypotheses in the counting tests, not derived by simulation.
"""
from collections import Counter
from itertools import product
from random import Random

F = 8
LOW = 8


def levels(radius):
    x = LOW
    while x <= max(radius):
        yield x
        x *= F


def excursions(radius, M):
    """Closed state intervals, including initial and terminal runs."""
    i = 0
    n = len(radius)
    while i < n:
        if radius[i] < M:
            i += 1
        else:
            a = i
            while i < n and radius[i] >= M:
                i += 1
            yield a, i-1, max(radius[a:i])


def shell_test(r, cost, counts):
    """Test the assignment of each band, including one-step jumps."""
    n = len(r)-1
    L = list(levels(r))
    big = {M: [(a, b) for a, b, high in excursions(r, M) if high >= F*M] for M in L}
    assigned = set()
    parts = [None]*n
    total = 0
    for a, b in big.get(LOW, ()):
        if a:
            assert parts[a-1] is None and r[a-1] < LOW
            parts[a-1] = "entry"
        i = a
        while i <= b and i < n:
            M = max(m for m in L if m <= r[i])
            start = i
            budget = 0
            total += M*M
            while True:
                assert LOW <= r[i] and M <= F*r[i] and r[i] < F*F*M
                assert parts[i] is None
                parts[i] = "marked"
                budget += cost[i]
                i += 1
                if budget >= M*M:
                    key = None
                    counts["budget"] += 1
                    break
                if r[i] >= M*F*F:
                    target = next(pair for pair in big[F*M] if pair[0] <= i <= pair[1])
                    key = ("up", M, target)
                    counts["up"] += 1
                    break
                if r[i]*F < M or i > b:
                    if M == LOW:
                        key = ("bottom", M, (a, b))
                        counts["bottom"] += 1
                    else:
                        target = next(pair for pair in big[M//F]
                                      if pair[0] <= start <= pair[1])
                        assert target[1] < i
                        key = ("down", M, target)
                        counts["down"] += 1
                    break
                if i == n:
                    key = ("horizon",)
                    counts["horizon"] += 1
                    break
            if key is not None:
                assert key not in assigned
                assigned.add(key)
    for i, kind in enumerate(parts):
        if kind is None:
            assert max(r[i:i+2]) < LOW*F
    weighted = sum(m*m*len(big[m]) for m in L)
    assert total <= sum(cost)+(F*F+2)*weighted+max(r)**2
    for M in L:
        very = sum(top >= M*F*F for a, b, top in excursions(r, M))
        assert very <= len(big.get(F*M, ()))
    counts["words"] += 1


def budget_test(r, counts):
    """A failed budget on skipped shells is charged to squared jumps."""
    n = len(r)-1
    q = [(a-b)**2 for a, b in zip(r, r[1:])]
    bills = Counter()
    overlap = Counter()
    for M in levels(r):
        for a, b, top in excursions(r, M):
            if not a or b == n or not 3*M <= top < F*F*M:
                continue
            if 32*sum(q[a-1:b+1]) <= M*M:
                continue
            if 2*r[a-1] < M:
                bills[a-1] += M*M
                counts["skipped"] += 1
            else:
                for k in range(a-1, b+1):
                    assert M <= 2*r[k] < 2*F*F*M
                    overlap[k] += 1
                counts["local"] += 1
    assert max(overlap.values(), default=0) <= 3
    for k, bill in bills.items():
        assert (F*F-1)*bill <= 4*q[k]*F*F


def cover_test(r, covered, counts):
    """Check the combinatorial part of (4), conditional on covers.

    A pair is tested when the right cover occurs by exit and the last
    cover before the 3M crossing is strictly earlier than that crossing.
    These are precisely the features used to charge the interval.
    """
    intervals = Counter()
    used = Counter()
    n = len(r)-1
    next_cover = {}
    last = None
    for i in range(n+1):
        if covered[i]:
            if last is not None:
                next_cover[last] = i
            last = i
    for M in levels(r):
        prev = None
        for a, b, top in excursions(r, M):
            if top < 3*M:
                continue
            eligible = 0 < a and b < n and top < M*F*F
            if eligible:
                peak = next(i for i in range(a, b+1) if r[i] == top)
                end = next((i for i in range(b, peak-1, -1) if covered[i]), None)
                if top >= M*F and prev is not None and end is not None:
                    p = next(i for i in range(a, b+1) if r[i] >= 3*M)
                    s = next(i for i in range(p, prev-1, -1) if covered[i])
                    if s < p:
                        t = next_cover[s]
                        assert s < p < t <= end and M <= r[t] < F*F*M
                        assert not any(covered[s+1:t])
                        used[s, t] += 1
                        for k in range(s, p):
                            intervals[k] += 1
                        counts["returns"] += 1
                prev = end
            else:
                prev = None
    assert max(used.values(), default=0) <= 1
    assert max(intervals.values(), default=0) <= 1
    counts["tested overlap"] = max(counts["tested overlap"], max(used.values(), default=0))


def run():
    counts = Counter()
    rng = Random(20261213)
    values = (1, 8, 24, 64, 192, 512, 4096)
    for r in product(values, repeat=5):
        q = [0]*(len(r)-1)
        shell_test(r, q, counts)
        budget_test(r, counts)
    for _ in range(3000):
        r = [rng.choice(values)*rng.randint(1, 3) for i in range(32)]
        shell_test(r, [rng.choice((0, 1, 64, 4096, 65536)) for _ in r[:-1]], counts)
        budget_test(r, counts)
        cover_test(r, [rng.randrange(5)==0 for _ in r], counts)
    # Nested levels, skipped thresholds and arbitrary placements of covers.
    r = [1, 256, 72, 12, 1, 24, 200, 300, 512-1, 88, 12, 1]
    # The same occurrence cannot be large at both levels without a
    # very-large excursion at the smaller one. The bound of two is safe.
    for flags in product((False, True), repeat=len(r)):
        cover_test(r, flags, counts)
    for field in ("budget", "up", "down", "bottom", "horizon",
                  "skipped", "local", "returns"):
        assert counts[field] > 0
    print(dict(counts))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run()
