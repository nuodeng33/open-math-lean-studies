"""UNBOUNDED.md. Exact separation of all nine low inputs at infinity.

Reuse the two characteristic-zero matrix and weight computations. No
specialization of the high outputs or of the low outputs is needed.
"""

from functools import cache

import three_infinity as inf
import three_vertical as vert

if not __debug__:
    raise RuntimeError("Keep assertions on")

low = (3, 5, 7, 8, 9, 11, 13, 14, 16)
keys = ("F", "G", "A")
lengths = (2, 2, 1)
zero_low = {f"Y{i}": 0 for i in low}


def low_part(f):
    return f - f.subs(zero_low)


def inputs():
    # Check both constructions. Only column 6 changes, by a term
    # independent of m. All other low-label coefficients are zero.
    for f in (inf.H, inf.G, inf.chi, vert.F, vert.G, vert.chi):
        assert not low_part(f)
    for i in low:
        for j, col in enumerate(inf.row(i)):
            for k, f in enumerate(col):
                want = inf.q**2 * inf.Y[i] if (j, k) == (5, 0) else inf.zero
                assert low_part(f) == want
    Y = vert.Y
    variations = [Y[i] for i in (16, 13, 11, 9, 7)]
    variations.extend([
        Y[5] - vert.x * Y[8], Y[3] - vert.chi * Y[8],
        Y[14], vert.x * Y[3] - vert.chi * Y[5],
    ])
    for row, label in zip(vert.matrix(), variations, strict=True):
        assert all(not low_part(v) for v in row[:5])
        assert low_part(row[5]) == vert.q**2 * label


@cache
def support(key, i, j, k):
    f = inf.mat(key)[i][j][k]
    if j == 5:
        f = low_part(f)
    return tuple(inf.powers(f))


def variation(key, weights, count):
    # Expand along the last row. Each entry is a polynomial in m.
    rows = inf.mat(key)
    neg = float("-inf")

    @cache
    def entry(i, j, k):
        return max((inf.wt(t, weights) for t in support(key, i, j, k)), default=neg)

    @cache
    def degree(cols, h):
        if not cols:
            return 0 if h == 0 else neg
        i = len(cols) - 1
        return max(
            entry(i, j, k) + degree(cols[:a] + cols[a + 1:], h - k)
            for a, j in enumerate(cols)
            for k in range(min(h + 1, len(rows[i][j])))
        )

    raw = [degree(tuple(range(6)), h) for h in range(7)]
    assert all(v == neg for v in raw[count:])
    return raw[:count]


def check():
    inputs()
    for i, weights in enumerate(inf.modes):
        gaps = []
        for key, count in zip(keys, lengths, strict=True):
            # The only varying A coefficient is its constant term, whose
            # starting weight is the same in aug and dataset.
            full = inf.aug(key, weights, (1,) * count)
            delta = variation(key, weights, count)
            gaps.extend(max(f) - w for f, w in zip(full, delta, strict=True))
        assert gaps == [
            [10, 10, 12, 12, 12],
            [20, 20, 24, 26, 26],
            [7, 7, 8, 8, 8],
            [6, 6, 8, 8, 8],
        ][i]
        assert min(gaps) > 4
        print("weights", weights, "gaps", gaps)

    for mode, (weights, depth) in vert.modes.items():
        w = weights[4]
        upper = []
        for key, count in zip(keys, lengths, strict=True):
            change = variation(key, weights[:4], count)
            upper.append(max(d + j * w for j, d in enumerate(change)))
        # D4 = x D2 - chi D1.
        upper.append(weights[0] + max(upper[:2]))
        _, *tops = vert.tops[mode]
        gaps = [a - b for a, b in zip(tops, upper, strict=True)]
        assert gaps == {
            "V": [4, 4, 4, 4],
            "B": [4, 4, 5, 4],
            "B2": [6, 6, 7, 6],
            "S3": [12, 12, 12, 12],
            "S4": [16, 16, 16, 16],
        }[mode]
        for _, scale, K, det, orders, bounds in vert.cases[mode]:
            for gap, values in zip(gaps, orders, strict=True):
                assert scale * gap > max(map(int, values))
            if mode == "S3":
                # One further blowup at the common simple face root:
                # a gap of at least 2 from the P and Q weights suffices.
                p0 = 13 * K + 3 * (tops[0] + tops[1]) - 9 * w - 2 * det
                q0 = 9 * K + 3 * tops[2] + 2 * tops[3] - 6 * w - 2 * det
                assert (p0 - min(gaps[:2]), q0 - min(gaps[2:])) == (255, 174)
                assert p0 - min(gaps[:2]) <= bounds[0] - 2
                assert q0 - min(gaps[2:]) <= bounds[1] - 2
        print(mode, "gaps", gaps)


if __name__ == "__main__":
    check()
