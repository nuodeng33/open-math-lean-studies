"""Independent rational tests of the cubic solver. Run with assertions on."""

from fractions import Fraction as Q
from itertools import pairwise
from math import comb

from cubic_menu import Cubic, radical_sign

if not __debug__:
    raise RuntimeError("enable assertions")


def fits(n, t, b, w, terms):
    # Direct sum of at most two positive radicals, compared by two squarings.
    if t == 1:
        return sum((p + u) * (b + w / u) for p, u in terms) >= 1
    rem = 1 - sum((p + u) * (b * b + w * w / u) for p, u in terms)
    if rem <= 0:
        return True
    rad = [4 * (p + u) ** 2 * b * b * w * w / u for p, u in terms] + [Q(0)] * 2
    diff = rem * rem - rad[0] - rad[1]
    return diff <= 0 or diff**2 <= 4 * rad[0] * rad[1]


def check(n, t, b, w):
    a = Cubic(n, t, b, w)
    end = [
        all(fits(n, t, b, w, [(p, u)]) for u in range(1, n + 1 - p))
        for p in range(n + 1)
    ]
    for p in range(n + 1):
        assert end[p] == a.end(p)
    dist = []
    calls = 0
    for q in range(n + 1):
        best = 1 if end[n - q] else n + 2
        for p in range(q):
            ok = all(
                fits(n, t, b, w, [(p, u), (n - q, v)])
                for u in range(1, q - p)
                for v in range(1, q - p - u + 1)
            )
            assert ok == a.edge(p, q), (n, t, b, w, p, q)
            if ok:
                best = min(best, dist[p] + 1)
            calls += 1
        dist.append(best)
    m = min(dist[i] for i in range(n + 1) if end[i])
    menu = a.menu()
    assert len(menu) == m and a.menu(m - 1) is None
    assert end[n - menu[0]] and end[menu[-1]]
    assert all(a.edge(p, q) for p, q in pairwise(menu))
    if w == 0:
        assert list(menu) == list(a.exact_cover())
    return calls


def main():
    assert radical_sign([(Q(1), 2), (Q(-1, 3), 18)]) == 0
    assert radical_sign([(Q(1), 2), (Q(1), 3), (-Q(1), 10)]) < 0
    assert radical_sign([(Q(1), 2), (Q(-1), 2), (Q(1), 1)]) == 1
    assert radical_sign([(Q(1), 2), (Q(-14142135623730951, 10**16), 1)]) < 0
    ncases = edges = 0
    for n in list(range(1, 11)) + [14, 21]:
        for t in (1, 2):
            for b in (Q(1, 9), Q(1, 3), Q(1, 2), Q(1), Q(2)):
                for w in (Q(0), Q(1, 20), Q(1, 6), Q(1, 3), Q(1, 2)):
                    edges += check(n, t, b, w)
                    ncases += 1
    assert edges == 50 * sum(comb(n + 1, 2) for n in list(range(1, 11)) + [14, 21])
    print(
        "direct comparison, quadratic DP and greedy:", ncases, "games,", edges, "edges"
    )
    cases = [
        (64, 2, "1/16", "0"),
        (64, 2, "1/8", "0"),
        (64, 2, "1/8", "1/50"),
        (4000, 2, "1/64", "1/100"),
        (1000000, 2, "1/1000", "1/100"),
        (1000000, 1, "1/1000000", "1/1000"),
    ]
    for n, t, b, w in cases:
        menu = Cubic(n, t, b, w).menu()
        print(
            "n",
            n,
            "t",
            t,
            "b",
            b,
            "tolerance",
            w,
            "count",
            len(menu),
            "first/last",
            menu[0],
            menu[-1],
        )
    print(
        "PASS: exact comparisons include equality and both sides of the zero-error threshold."
    )


if __name__ == "__main__":
    main()
