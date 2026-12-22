"""Regular six-product inverses along paired and triple odd directions.
Python >= 3.10, python-flint. Run without -O, optionally pass --jobs 2.
"""

import argparse
import itertools
import json
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from odd_integer import SCALE, STEP, UNIT, Grid, P, Poly, Ring, W, Z, add, mul, nrm

DIM = 24
SLOTS = [j for j in range(28, 2, -1) if j not in (4, 27)]


def model(x, w, jac=False, raw=False):
    d, a, c, q = w
    h, b, j, k, v = x[:5]
    H = {8: 1, 6: h, 5: v, 3: h * (5 * v - a) / 2 + c / 3}
    T = {12: 1, 10: -h / 2, 9: (a - v) / 2, 7: -h * v / 2 + c / 3, 6: b, 5: j, 3: k}
    B = [H, {4: 1}, {2: 1}, {1: 1}, {0: 1}]

    def lin(i, lo):
        return add(*zip(x[i : i + 5 - lo], B[lo:], strict=True))

    M = add((1, T), (1, lin(6, 0)))
    D = add((1, H), (1, lin(11, 1)))
    N = lin(15, 0)
    V = lin(20, 1)
    # Expand as a difference of squares to check the original paired factors.
    prod = add((1, mul(M, M)), (-1, mul(N, N)), (x[24], B[4]))
    plus = add((1, M), (1, N))
    Y = add((1, mul(D, prod)), (1, mul(V, plus)), (-1, {29 - 2 * d: q}))
    if raw:
        return Y
    val = [Y[i] for i in SLOTS]
    if not jac:
        return val
    dm = add((2, mul(D, M)), (1, V))
    dn = add((-2, mul(D, N)), (1, V))
    dh = add((x[6], dm), (x[15], dn), (1, prod))

    def half(row):
        return {i: (Ring(z, 0) if type(z) is int else z) / 2 for i, z in row.items()}

    hcol = add(
        (1, mul(dh, {6: 1, 3: (5 * v - a) / 2})), (-1, half(mul(dm, {10: 1, 7: v})))
    )
    vcol = add((1, mul(dh, {5: 1, 3: 5 * h / 2})), (-1, half(mul(dm, {9: 1, 7: h}))))
    cols = [hcol, mul(dm, {6: 1}), mul(dm, {5: 1}), mul(dm, {3: 1}), vcol]
    for block, lo in [(dm, 0), (prod, 1), (dn, 0), (plus, 1)]:
        cols.extend(mul(block, k) for k in B[lo:])
    cols.append(D)
    assert len(cols) == DIM
    return val, [
        [
            column.get(i, 0)
            if isinstance(column.get(i), Ring)
            else Ring(column.get(i, 0), 0)
            for column in cols
        ]
        for i in SLOTS
    ]


def guard(x, w, r):
    _, a, c, _ = w
    h, v = x[0], x[4]
    if any(abs(k.p[0]) <= nrm(k.p.right_shift(1)) + r for k in (v, x[15])):
        return False
    det = (15 * h * (4 * v - a) + 2 * c).scaled(2)
    eps = 15 * r * (4 * (nrm(h.p) + nrm(v.p) + r) + nrm(a.p))
    return abs(det[0]) > nrm(det.right_shift(1)) + eps


def unpack(data):
    d, mode, u, l, r, seed = data
    L = {2: 1, 3: 3, 4: 6}.get(d, 10)
    assert 2 <= d <= 13 and u != 0 and len(seed) == 24
    base = u * (W // UNIT)
    if abs(mode) == 2:
        assert l == r == 0 and u * mode > 0
        return d, Ring(0), Ring(W), Ring(base)
    assert mode in (0, -1, 1)
    up = Z(L * u) ** d * (SCALE[6] // (UNIT**d))
    if mode == 0:
        assert -STEP <= l < r <= STEP
        return (
            d,
            Ring(W),
            Ring(base),
            Ring(
                Poly(
                    [abs(up) * (l + r) // (2 * STEP), abs(up) * (r - l) // (2 * STEP)]
                ),
                6,
            ),
        )
    assert 0 <= l < r <= STEP
    return (
        d,
        Ring(W),
        Ring(Poly([base * (l + r) // (2 * STEP), base * (r - l) // (2 * STEP)])),
        Ring(mode * up, 6),
    )


def test(data):
    grid = Grid(DIM, model, unpack, guard)
    if data[1] == 1 and data[0] in (2, 3):
        return grid.test(data, 42, 35, 18)
    return grid.test(data, 24, 20, 11)


def check_columns():
    # Exact consistency check at an integer point. Take a formal directional
    # derivative down every input column and check the high slots as well.
    w = (6, Ring(5 * W), Ring(-3 * W), Ring(7 * W))
    z = [(i * i + 4 * i + 1) % 13 - 6 for i in range(25)]
    x = [Ring(t * W) for t in z]
    _, J = model(x, w, True)
    for j, i in enumerate([*range(5), *range(6, 25)]):
        y = x.copy()
        y[i] = Ring(Poly([z[i] * W, W]))
        out = model(y, w, raw=True)
        for k, want in [(32, 1), (31, 0), (30, 0), (29, 5), (27, -3)]:
            v = out.get(k, 0)
            assert (
                v.scaled(P) == Poly([want * SCALE[P]])
                if isinstance(v, Ring)
                else v == want
            )
        for r, k in enumerate(SLOTS):
            assert out[k].scaled(P)[1] == J[r][j].scaled(P)[0]


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--file", type=Path, default=Path(__file__).with_name("odd-even32.json")
    )
    ap.add_argument("--jobs", type=int, default=1)
    args = ap.parse_args()
    check_columns()
    rows = json.loads(args.file.read_text(encoding="ascii"))
    assert len(rows) == 61
    for row in rows:
        assert len(row) == 7
        scale = row.pop()
        assert type(scale) is int and scale == {2: 1, 3: 3, 4: 6}.get(row[0], 10)
        assert row[1] or row[2] > 0
        assert len(row) == 6 and all(type(x) is int for x in [*row[:5], *row[-1]])
        unpack(row)
    for d in range(2, 14):
        for mode in range(-2, 3):
            edges = sorted((l, r) for i, m, u, l, r, x in rows if (i, m) == (d, mode))
            if abs(mode) == 2:
                assert edges == [(0, 0)]
            else:
                assert edges[0][0] == (0 if mode else -STEP) and edges[-1][1] == STEP
                assert all(r == l1 for (_, r), (l1, _) in itertools.pairwise(edges))
    print("Exact directional derivative and high slots checked at the test point")
    print("All 12 values of d and all five signed parameter charts covered")
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        scores = list(pool.map(test, rows))
    for d in range(2, 14):
        sc = [y for row, y in zip(rows, scores, strict=True) if row[0] == d]
        print("d", d, "records", len(sc), "max score times 1e9 <=", max(sc))
    print("PASS", len(scores), "records, max score times 1e9 <=", max(scores))


if __name__ == "__main__":
    main()
