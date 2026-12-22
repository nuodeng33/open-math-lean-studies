"""Exhaust the chronological prefixes and check the seven exclusions in FIFTEEN.md."""

import re
import sys
from collections import Counter
from functools import lru_cache
from itertools import pairwise
from pathlib import Path

from bellman import children
from synthesize import prefixes

REFERENCE = Path(__file__).with_name("prefix-window-15.txt")


@lru_cache(None)
def loss(D, edge):
    (value,) = tuple(
        e for a, b, z, e in children(D, 0, 25, need=edge[2]) if (a, b, z) == edge
    )
    return value


def records(path):
    lines = path.read_text(encoding="utf8").splitlines()
    assert lines[0] in (
        "products 15 minimum 201 window 9",
        "products 15 minimum 201 window 15",
    )
    assert lines[-1] == "REQUIRES TERMINAL TEST"
    found = []
    for item in lines:
        if item.startswith("candidate"):
            r, *d, a, b, z, _e, F = map(int, re.findall(r"\d+", item))
            D = tuple(d)
            assert (
                len(D) == 15 and tuple(sorted(set(D), reverse=True)) == D and D[-1] == 1
            )
            assert z not in D and z <= r and (r == z or r in D)
            assert loss(D, (a, b, z)) == F
            found.append((r, D, (a, b, z)))
    counts = Counter(row[0] for row in found)
    expected = {
        int(x[1]): int(x[5])
        for x in (s.split() for s in lines if s.startswith("degree "))
    }
    assert all(counts[r] == val for r, val in expected.items())
    assert counts == Counter({201: 142, 202: 1}) and len(found) == len(set(found))
    return sorted(found)


def classify(r, D, word, fees):
    a = D[1]
    b = D[2]
    slack = 226 - r - sum(d > r for d in D) - sum(fees)
    assert slack >= 0
    if D[0] >= 1000:
        assert a > r and D[0] == 2 * a
        assert word[-2:] == ((a, a, 2 * a), (a, a, r))
        if 2 * b <= a:
            return "remove a product"
        # All remaining outputs live in V_13 squared, even allowing arbitrary rank.
        high = {i + j for i in D[1:] for j in D[1:] if i + j > r}
        assert 156 - sum(fees[:13]) + 107 - len(high) < r + 1
        return "product dimension"

    assert r == 201
    if D[0] == 480:
        assert D[:5] == (480, 320, 240, 160, 80)
        assert word[-3:] == ((240, 240, 480), (240, 240, 320), (160, 160, 201))
        assert 132 - sum(fees[:12]) + 14 + 63 < r + 1
        return "three parallel products"
    if D[:2] == (320, 160):
        assert word[-2:] == ((160, 160, 320), (160, 160, 201))
        assert D[1] + D[3] == 2 * D[2] and 2 * D[3] > max(r, D[1] + D[4])
        assert 156 - sum(fees[:13]) + 15 + 45 < r + 1
        return "three high directions"

    A = D[2]
    assert D[:4] in ((288, 192, 144, 96), (320, 240, 160, 80))
    assert word[-1] == (A, A, r) and 2 * D[3] < r and r - A not in D
    if word[-2] == (D[1], D[3], D[0]):
        assert slack == 0
        if A == 144:
            assert word[-4:] == (
                (96, 96, 192),
                (96, 96, 144),
                (192, 96, 288),
                (144, 144, 201),
            )
            assert D[4] == 48 and fees[-3] == 2
            return "early forced coordinate"
        assert word[-3:] == ((160, 80, 240), (240, 80, 320), (160, 160, 201))
        assert fees[-2] == 2
        return "late forced coordinate"
    if word[-2][2] == D[1]:
        assert word[-3:] == ((A, A, 2 * A), (A, A, D[1]), (A, A, r))
    else:
        assert word[-2] == (A, A, 2 * A)
        if A == 160:
            assert word[-3] == (160, 80, 240)
    return "missing pivot"


def run(rows):
    counts = Counter()
    for r, D, end in rows:
        cap = 226 - r - sum(d > r for d in D) - loss(D, end)
        seen = 0
        for prefix in prefixes(D, cap):
            word = prefix + (end,)
            if any(a[2] > b[0] + b[1] for a, b in pairwise(word)):
                continue
            old = (1,)
            fees = []
            for edge in word:
                fees.append(loss(old, edge))
                old = tuple(sorted((*old, edge[2]), reverse=True))
            assert len(word) == 15 and old == tuple(sorted((*D, end[2]), reverse=True))
            counts[r, classify(r, D, word, fees)] += 1
            seen += 1
        assert seen > 0
    for (r, name), num in sorted(counts.items()):
        print(r, name, num)
    assert sum(counts.values()) == 598
    print("All 598 ordered histories excluded.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    data = records(REFERENCE)
    for file in sys.argv[1:]:
        assert records(Path(file)) == data
        print("Terminal records agree:", Path(file).name)
    run(data)
