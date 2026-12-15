"""Exact checks for FINITE-LIFT.md in polynomial rings over Q."""

import three_infinity as original
from flint import fmpq_mpoly_ctx

if not __debug__:
    raise RuntimeError("Keep assertions on")


def coefficients():
    ctx = fmpq_mpoly_ctx.get(
        (
            "z",
            "l",
            "a",
            "b",
            "c",
            "d",
            "p",
            "H0",
            "H1",
            "H2",
            "U0",
            "U1",
            "U2",
            "U3",
            "V0",
            "V1",
            "V2",
            "V3",
        )
    )
    z, l, a, b, c, d, p, h0, h1, h2, u0, u1, u2, u3, v0, v1, v2, v3 = ctx.gens()
    h = h0 + h1 * z + h2 * z**2
    U = u0 + u1 * z + u2 * z**2
    U3 = U + u3 * z**3
    V = v0 + v1 * z + v2 * z**2 + v3 * z**3
    C = a + b * z
    D = c + d * z
    first = l * U3 - C * h
    second = l * V - D * h
    q = l * U - p * h

    def specialized(f, g):
        R = f.resultant(g, 0)
        quot, rem = divmod(R, l**2)
        assert not rem
        return quot.subs({"l": 0})

    rhs = C.resultant(D, 0) * h.resultant(C * V - D * U3, 0)
    rhs2 = p * h.resultant(p * V - D * U, 0)
    assert rhs and rhs2
    assert specialized(first, second) in (rhs, -rhs)
    assert specialized(q, second) in (rhs2, -rhs2)
    print("Rank-four homogeneous resultant identities verified.")


def chart_weights():
    for name, wy, wm, cols, rows in [
        ("c", 0, 1, [2, 2, 2, 2, 1, 0], [2, 2, 2, 2, 2, 2, 3, 3, 3]),
        ("y", 1, 2, [5, 4, 4, 4, 3, 0], [4, 4, 4, 5, 5, 4, 6, 6, 6]),
    ]:
        nrows = (16, 13, 11, 9, 7, 14, 8, 5, 3)
        for i, cost in zip(nrows, rows, strict=True):
            for v, col in zip(original.row(i), cols, strict=True):
                for j, w in enumerate(v):
                    if not w:
                        continue
                    assert (
                        max(int(m[1]) * wy + int(m[3]) for m in w.monoms()) + j * wm
                        <= cost - col
                    ), (name, i, j)
        d = sum(rows[:5]) - sum(cols)
        h = d + rows[5]
        f = d + rows[6]
        # Undo m -> m/t^wm in the two homogeneous resultants.
        assert (6 * f - 9 * wm - 2 * d, 3 * h + 2 * f - 6 * wm - 2 * d) == (
            13 * wm,
            9 * wm,
        )
        print(name, "column and row scaling verified", d, h, f)


if __name__ == "__main__":
    coefficients()
    chart_weights()
