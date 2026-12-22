"""Open-image and history checks, without assuming degree monotonicity."""

from bellman import chart, children, scan
from prefix_columns import ranks
from synthesize import histories, root_gap


def slack(p, r):
    D = (1,)
    charge = 0
    for edge in p:
        (loss,) = (ell for a, b, z, ell in children(D, 0, 20) if (a, b, z) == edge)
        charge += loss
        D = tuple(sorted(D + (edge[2],), reverse=True))
    return len(p) ** 2 + 1 - r - charge - sum(d > r for d in D)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    paths = [
        p
        for row in scan({7: 41}, verbose=False)
        if row[1] == 41
        for p in histories(row)
        if root_gap(p, 41) is None
    ]
    assert len(paths) == len(set(paths)) == 5
    for p in paths:
        assert slack(p, 41) == 0
        print("41, zero slack", p)
    w = ((1, 1), (2, 2), (4, 1), (5, 4), (9, 9), (18, 18), (36, 5))
    for prime in (127, 257):
        d, k, _ = chart(w, seed=1, p=prime)
        r, _ = ranks(w, 41, prime)
        assert d == 41 and r == k == 42
        print("41, prime", prime, "full evaluation and coefficient ranks", k, r)
    D = {1}
    for n in (2, 3, 5, 10, 20, 40, 43):
        assert any(n - d in D for d in D)
        D.add(n)
    print("43 monomial chain verified")
