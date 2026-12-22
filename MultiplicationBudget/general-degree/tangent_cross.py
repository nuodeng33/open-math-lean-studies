"""Jets of nonpositive tangent fields in the three core degrees."""

from flint import nmod_mat as Mat

from readout_jets import lift, low, sizes
from readout_reverse import inverse_series

if not __debug__:
    raise RuntimeError("enable assertions")

order = 36


def trial(kind, p, reverse):
    n = sizes[kind]
    if reverse:
        y, d, D, z, hi = inverse_series(kind, n, p, order)
    else:
        assert p == 1009
        y, d, D0, z = lift(kind, order, with_program=True)

        def D(i, j):
            return D0[i][j]

        hi = [j for j in range(n) if j not in low + (0, 1, 2, 4)]
    one, u, v, w = d
    if kind == "A":
        l, j = z[0], z[1]
        B2 = [one, u, l]
        B3 = B2 + [v, j]
        B5 = B3 + [w, u * u, l * u, l * l, u * v, u * j, l * v, z[4], z[8], z[14]]
    else:
        B2 = [one, u]
        B3 = B2 + [v]
        extra = {
            "B": [4, 8, 12],
            "C": [4, 8, 15],
            "7": [4, 8, 12],
            "39": [4, 8, 12, 45],
        }[kind]
        B5 = B3 + [w, u * u] + [z[j] for j in extra]
        if kind in ("7", "39"):
            B5.append(z[15] * z[19])
    bases = [B2, B3, B5]
    rows = []
    for i in range(3):
        cols = [D(i, j) * pol for j in low for pol in [one, *y]]
        cols.append(D(i, 7) * y[0])
        cols.extend(int(k == i) * b for k, B in enumerate(bases) for b in B)
        cols.extend(D(i, j) for j in hi)
        rows.append(cols)
    M = Mat([[int(c[j]) for c in line] for j in range(order) for line in rows], p)
    m = M.ncols() - 1
    omitfrom = {"A": 108, "B": 26, "C": 26, "7": 29, "39": 32}[kind]
    idx = [r for r in range(3 * order) if r < omitfrom or r % 3 != 2][:m]
    assert len(idx) == m and M.rank() == m
    minor = Mat([[int(M[i, j]) for j in range(m)] for i in idx], p)
    assert minor.det()
    return int(minor.det())


if __name__ == "__main__":
    for tag, first, second in [
        ("A", 198, 32627),
        ("B", 444, 30006),
        ("C", 330, 18077),
        ("7", 434, 6608),
        ("39", 856, 37964),
    ]:
        f = trial(tag, 1009, False)
        r = trial(tag, 1009, True)
        t = trial(tag, 65537, True)
        print(tag, "forward, reverse, second prime:", f, r, t)
        assert f == r == first and t == second
