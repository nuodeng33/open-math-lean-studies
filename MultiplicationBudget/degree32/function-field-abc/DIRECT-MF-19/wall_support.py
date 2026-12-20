"""Bounds for the four explicit exceptional loci in WALLS.md.
Use the pinned synthesis directory on PYTHONPATH and keep assertions enabled.
"""

from functools import lru_cache

import a_norm_sextics as m
import sympy as sp
from a_vertical_degree import critical


def sylvester(f, g, variable):
    def entries(poly):
        p = sp.Poly(poly, variable, m.x, m.y, m.z)
        return [
            max((sum(mon[1:]) for mon in p.monoms() if mon[0] == i), default=-100)
            for i in range(p.degree(variable) + 1)
        ]

    a = entries(f)
    b = entries(g)
    size = len(a) + len(b) - 2
    rows = []
    for vec in [a, b]:
        for i in range(size + 1 - len(vec)):
            rows.append([-100] * i + vec + [-100] * (size - i - len(vec)))

    @lru_cache(None)
    def score(mask):
        if not mask:
            return 0
        row = rows[size - mask.bit_count()]
        return max(
            (
                row[i] + score(mask - (1 << i))
                for i in range(size)
                if mask & (1 << i) and row[i] >= 0
            ),
            default=-1000,
        )

    return a, b, score((1 << size) - 1)


def main():
    h, f, g = m.sigma()
    u, v = m.axis(m.graph())
    assert sylvester(f, g, h) == (
        [0, -100, 1, -100, 1, 0, 0],
        [0, 0, 1, 1, 1, 0, 0, 0],
        9,
    )
    assert sylvester(u, v, m.B) == ([3, 3, 3, 3, 3, 0, 0], [2, 2, 2, 2, 2, 1], 25)
    print("Sigma and Upsilon: Sylvester bounds 9 and 25")
    P, _, D, B = critical()
    for eq, w in zip((P, D, B), (10, 12, 13), strict=True):
        assert max(k[3] + 2 * k[6] + 10 * sum(k[10:14]) for k in eq.monoms()) == w
    print("Lambda: 10,12,13 at weights 1,2,10")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled.")
    main()
