"""Check how moving high labels enter the two strict R3 charts.
Run against the pinned synthesis source listed in README.md.
"""

from fractions import Fraction

import a_linear_large as lin
import a_linear_quartic as quart
from a_shift_high import ctx

if not __debug__:
    raise RuntimeError("Run with assertions.")

axes = (7, 9, 11, 13)
high = tuple(i + 19 for i in axes)
low = (27, 25, 24, 22)
assert tuple(ctx.names()[i] for i in high + low) == tuple(
    "R" + str(i) for i in axes + (8, 6, 5, 3)
)


def check(mode):
    if mode == "L":
        weights = {
            0: 5,
            1: 5,
            37: 5,
            40: 5,
            **{j: 23 - j for j in range(7, 22)},
            **{j: 51 - j for j in range(22, 35)},
        }
        rows = lin.rows
        expected = (15, 15, 12, 12)
    else:
        weights = {
            0: 5,
            1: 5,
            34: 5,
            35: 9,
            37: 5,
            **{j: 23 - j for j in range(7, 22)},
            **{j: 34 - j for j in range(22, 34)},
        }
        rows = quart.Ge + [quart.F5]
        expected = (9, 9, 6, 6)
    for j, goal in zip(high, expected):
        orders = {}
        for i, f in enumerate(rows):
            if i == 6 or (i == 5 and mode == "T"):
                continue
            for mi in f.monoms():
                m = [int(x) for x in mi]
                if not m[j]:
                    continue
                assert m[j] == 1 and not sum(m[k] for k in low)
                exponent = sum(m[k] * s for k, s in weights.items())
                if mode == "L":
                    exponent -= 0 if i == 2 else 5
                else:
                    # r*R_i -> rho^(32-i) R_i eps^3/delta.
                    assert m[34] >= 1
                    exponent += 51 - j + 6 - weights[j] - weights[34]
                    exponent -= 9 if i in (2, 8) else 14
                orders[i] = min(exponent, orders.get(i, exponent))
        assert min(orders.values()) == 3 * goal
        print(mode, ctx.names()[j], {k: str(Fraction(v, 3)) for k, v in orders.items()})
        assert Fraction(271, 100) * (15 - (j - 19)) < Fraction(
            29 * goal, 18 if mode == "L" else 12
        )
    degree = 18 if mode == "L" else 12
    rates = (17, 17, 18, 11) if mode == "L" else (11, 11, 12, 8)
    assert all(degree * h < 29 * c for h, c in zip((24, 26, 27, 16), rates))


if __name__ == "__main__":
    check("L")
    check("T")
    print("All high-slot valuations and chart overlaps passed.")
