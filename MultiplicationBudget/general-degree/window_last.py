"""Reconstruct the small last cases by the earlier Python recurrence."""

from itertools import pairwise

import bellman
from synthesize import prefixes

cases = [
    (151, 128, (256, 128, 124, 64, 60, 32, 28, 16, 12, 8, 4, 2, 1)),
    (151, 96, (192, 188, 96, 92, 48, 44, 24, 20, 12, 8, 4, 2, 1)),
    (151, 96, (384, 192, 144, 96, 48, 44, 24, 20, 12, 8, 4, 2, 1)),
    (175, 160, (320, 160, 155, 80, 75, 40, 35, 20, 15, 10, 5, 4, 2, 1)),
]


def loss(d, edge):
    a, b, z = edge
    return next(
        k for x, y, w, k in bellman.children(d, 0, 50, need=z) if (a, b, z) == (x, y, w)
    )


def audit(r, head, d):
    m = len(d)
    last = (head, head, r)
    budget = m * m + 1 - r - sum(z > r for z in d) - loss(d, last)
    paths = prefixes(d, budget)
    ordered = 0
    maxima = []
    for path in paths:
        word = path + (last,)
        if any(u[2] > v[0] + v[1] for u, v in pairwise(word)):
            continue
        ordered += 1
        # Only use specific cuts needed for these examples.
        k = 10 if d[0] == 192 else m - 2
        old = (1,)
        charge = 0
        for edge in word[:k]:
            charge += loss(old, edge)
            old = tuple(sorted((*old, edge[2]), reverse=True))
        if max(a for a, b, z in word[k:]) >= min(z for a, b, z in word[k:]):
            raise ArithmeticError("cut is not parallel")
        n = k + 1
        q = min(n, 2 * (m - k))
        price = q * n - q * (q - 1) // 2
        if d[0] != 192:
            if q != 4 or 2 * old[1] <= max(r, old[0] + old[2]):
                raise ArithmeticError("missing zero block")
            # q=4: rectangular ranks 0,1,2 give 4n-14, 4n-10,
            # 4n-9 (less one if the first rectangular entry vanishes).
            price = max(4 * n - 14, 4 * n - 10, 4 * n - 9 - int(old[0] + old[2] > r))
        maxima.append(k * (k - 1) - charge + n + 1 + price)
    print(
        "degree",
        r,
        "top",
        d[0],
        "prefixes",
        len(paths),
        "ordered",
        ordered,
        "upper counts",
        sorted(set(maxima)),
        "need",
        r + 1,
    )
    if not paths or any(k > r for k in maxima):
        raise ArithmeticError("unresolved predecessor")


if __name__ == "__main__":
    for case in cases:
        audit(*case)
    print("PASS")
