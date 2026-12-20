"""Exact degree checks for B-EIGHT.md.  Run with Python assertions enabled."""

from itertools import product

from b_seven import (
    NAMES,
    WEIGHTS,
    allowed,
    d_rows,
    field_witness,
    name,
    rows,
    unit7,
    volumes,
    weight,
)
from sympy import Poly, symbols

OUTER = [
    (0, 0, 0, 1, 1, 1, 1, 3),
    (0, 0, 0, 2, 1, 2, 3, 6),
    (0, 0, 0, 2, 2, 1, 3, 6),
    (1, 1, 1, 2, 2, 2, 3, 7),
    (0, 1, 2, 2, 2, 2, 2, 8),
    (1, 1, 2, 2, 3, 3, 3, 9),
    (1, 2, 2, 2, 3, 3, 4, 10),
    (1, 2, 2, 3, 3, 3, 4, 11),
    (1, 2, 2, 3, 3, 4, 5, 12),
    (1, 2, 2, 3, 4, 3, 5, 12),
    (1, 2, 2, 3, 4, 4, 4, 12),
    (1, 2, 3, 3, 4, 4, 4, 13),
    (1, 3, 3, 3, 4, 5, 6, 15),
    (2, 2, 3, 4, 4, 5, 6, 15),
    (2, 3, 2, 4, 5, 4, 6, 15),
    (2, 2, 2, 5, 4, 6, 8, 18),
    (2, 2, 2, 5, 6, 4, 8, 18),
    (2, 3, 3, 4, 6, 6, 6, 18),
    (2, 4, 5, 6, 6, 7, 8, 23),
    (2, 3, 6, 4, 6, 8, 6, 24),
    (2, 4, 5, 6, 8, 7, 10, 25),
    (2, 4, 6, 7, 10, 8, 12, 30),
    (2, 6, 5, 7, 8, 10, 12, 30),
    (4, 6, 7, 8, 10, 11, 12, 33),
    (4, 6, 9, 8, 12, 13, 12, 39),
]


def rep(word):
    return tuple(word.count(x) for x in NAMES)


def supports():
    base = d_rows()
    G = [set(row) for row in base]
    # Extend the seven monomial weights by 9 for theta. It does not contribute to j.
    for m in rows(WEIGHTS + (9,)):
        if not m[-1]:
            continue
        j = sum(m[:4])
        g = 33 - weight(m) - 9 * m[-1]
        if g == 1 or (
            sum(m) == 3 and ((j == 1 and g in (2, 3, 5)) or (j == 2 and g == 5))
        ):
            continue
        for i, x in enumerate(m[:-1]):
            if x:
                for parts in product((-1, 0, 1, 2), repeat=m[-1]):
                    G[i].add(
                        tuple(
                            b + parts.count(k) - int(i == k)
                            for k, b in enumerate(m[:-1])
                        )
                    )
    extra = [{name(x) for x in g.difference(row)} for g, row in zip(G, base)]
    assert extra == [set()] * 4 + [{"de", "vt"}, {"ds", "ve"}, {"ut", "vt", "dt", "vs"}]
    added = {
        name(tuple(x + y for x, y in zip(m, unit7(i))))
        for i, g in enumerate(G)
        for m in g
        if not allowed(tuple(x + y for x, y in zip(m, unit7(i))))
    }
    assert added == {"utt", "vtt", "dtt", "vee", "dse", "vst"}
    volumes(added, OUTER)

    # Both limits must survive arbitrary independent perturbations of G.
    assert [max(m[-1] for m in row) for row in G] == [1] * 7
    assert [max(m[3] + 2 * m[6] for m in row) for row in G] == [3, 3, 3, 2, 2, 2, 2]
    paths = (
        ("wt",),
        ("uuut", "dwt", "www"),
        ("t", "uwt"),
        ("vdt", "uut", "t"),
        ("et",),
        ("st",),
        ("dt", "vt"),
    )
    for row, monoms in zip(G, paths):
        assert all(rep(x) in row for x in monoms)
    u = symbols("u")
    f = Poly(u**8 + u**2 - 1, u)
    assert f.degree() == 8 and f.is_sqf and f.eval(0) != 0
    print("extended rows and both escaping systems (8+2) PASS")


if __name__ == "__main__":
    supports()
    field_witness(5292)
