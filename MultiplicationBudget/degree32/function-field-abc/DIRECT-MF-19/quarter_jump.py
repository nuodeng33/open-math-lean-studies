"""Check the fourth-root residue wall against the pinned real A index."""

from four_axis import leads, rows
from radial_six import upstream

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


def even_end(idx):
    from a_shift_high import S, ctx, l, one, zero

    d = leads(idx)
    hh = [one]
    for j in range(1, 12):
        hh.append(
            (
                (S[16 - j] if j >= 2 else zero)
                - sum((hh[k] * hh[j - k] for k in range(1, j)), zero)
            )
            / 2
        )
    assert d == -8 * hh[9] and d.derivative(14) == -4 and hh[11].derivative(12) != 0
    P, D, W = rows(idx)
    arg = list(ctx.gens())
    p = arg[1]
    arg[6] = (S[14] - p) / 4
    P, D, W = [f.compose(*arg) for f in (P, D, W)]
    c = P.subs({1: 0, 3: 0})
    assert c.derivative(13) == -2 and not c.derivative(14)
    assert P.subs({1: 0}) == d * l / 2 + c
    assert (
        P.derivative(1).subs({1: 0}) + 2 * l**8 == zero
        or (P.derivative(1).subs({1: 0}) + 2 * l**8).degrees()[3] < 8
    )
    assert (D.subs({1: 0}) - d * l**3 - 3 * c * l**2).degrees()[3] <= 1
    assert (W.subs({1: 0}) - d * l**4 / 2 - 4 * c * l**3).degrees()[3] <= 2
    for f, limit in [(P, 8), (D, 8), (W, 9)]:
        assert max(m[3] for m in f.monoms() if m[1] > 0) <= limit
    print(
        "Fourth-root identity, slope at the origin and both subleading terms checked."
    )
    return d, c


def check(idx, d, c):
    Q = idx.Q
    for seed, expected in [(44, (6, 9)), (45, (-1, 2)), (46, (5, 8)), (47, (7, 10))]:
        pt = idx.buildpt(idx.gg.data(seed))
        pt[14] += next(iter(d.subs(pt).to_dict().values())) / 4
        assert not d.subs(pt) and c.subs(pt)
        # Verify regularity of every other signed sum on the wall itself.
        arr = idx.setup(pt)
        assert arr[0] and arr[1] and pt[20] and pt[33]
        n, i, j = idx.gc(pt, arr)
        f, g, h = idx.others(pt, arr[0])
        S = [idx.P([1])]
        for k in range(1, 12):
            S.append(
                (
                    (pt[23 - k] if k > 1 else 0)
                    - idx.z * pt[35 - k] / pt[34]
                    - sum((S[j] * S[k - j] for j in range(1, k)), idx.P([]))
                )
                / 2
            )
        f9, f10, f11 = S[-3:]
        test = 3 * (4 * f11 - 2 * idx.z * f10) ** 2 - 50 * (idx.z * f10) ** 2
        assert f9.degree() == 9 and f9[0] == 0 and f9[1] and f11[0] and test[0] > 0
        assert f9.gcd(f9.derivative() * test).degree() == 0
        den, num = idx.lcalc(pt, True)
        assert den.degree() == 50 and den.gcd(den.derivative() * num).degree() == 0
        fixed = idx.it(den, num)
        values = []
        for side in (-1, 1):
            new = pt.copy()
            new[14] -= Q(side * idx.sg(pt[34]), 2**16)
            v, terms = idx.total(new)
            assert terms[:8] == [side, fixed - 1, n, h, f, g, i, j]
            values.append(v)
        assert tuple(values) == expected
        print(
            "seed, wall S7, signed finite count and two indices:",
            seed,
            pt[14],
            fixed,
            values,
        )


if __name__ == "__main__":
    old = upstream()
    check(old, *even_end(old))
