"""Regular seven-product inverses along paired and triple odd directions.
Python >= 3.10, python-flint. Run without -O, optionally pass --jobs 2.
"""

import argparse
import itertools
import json
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from odd_integer import SCALE, STEP, UNIT, Grid, P, Poly, Ring, W, Z, add, mul, nrm

DIM = 36
SLOTS = [j for j in range(40, 2, -1) if j not in (4, 39)]
L = 10


def model(x, w, jac=False, raw=False):
    """Slot 2i+u denotes Z^i U^u, with U^2=0. Only x[5] is skipped."""
    d, a, c, q = w
    h, p, j, k, v = x[:5]
    H = {8: 1, 6: h, 5: v, 3: h * (7 * v - a) / 3 + c / 4}
    T = {12: 1, 10: -h / 3, 9: (a - v) / 3, 7: -h * v / 3 + c / 4, 6: p, 5: j, 3: k}
    V = [T, H, {4: 1}, {2: 1}, {1: 1}, {0: 1}]

    def lin(i, lo, hi):
        return add(*zip(x[i : i + (hi - lo)], V[lo:hi], strict=True))

    M = add((1, T), (1, lin(6, 1, 5)))
    R = add((1, H), (1, lin(10, 2, 5)))
    N = lin(13, 1, 5)
    K = lin(17, 1, 5)
    E = add((1, mul(R, R)), (-1, mul(K, K)))
    Q0 = add((1, mul(M, R)), (-1, mul(N, K)))
    F = add(
        (1, mul(M, M)), (-1, mul(N, N)), (x[21], E), (x[22], Q0), (1, lin(23, 0, 6))
    )
    G = add((1, Q0), (1, lin(29, 0, 6)))

    Y = add((1, mul(F, G)), (x[35], T), (x[36], H), (-1, {41 - 2 * d: q}))
    if raw:
        return Y
    val = [Y[i] for i in SLOTS]
    if not jac:
        return val
    fg = add((1, F), (x[22], G))
    dm = add((2, mul(M, G)), (1, mul(R, fg)))
    dr = add((2 * x[21], mul(R, G)), (1, mul(M, fg)))
    dn = add((-2, mul(N, G)), (-1, mul(K, fg)))
    dk = add((-2 * x[21], mul(K, G)), (-1, mul(N, fg)))
    dt = add((1, dm), (x[23], G), (x[29], F), (x[35], V[-1]))
    dh = add(
        (1, dr),
        (x[6], dm),
        (x[13], dn),
        (x[17], dk),
        (x[24], G),
        (x[30], F),
        (x[36], V[-1]),
    )

    def third(p):
        return {j: (Ring(q, 0) if type(q) is int else q) / 3 for j, q in p.items()}

    du = add(
        (1, mul(dh, {6: 1, 3: (7 * v - a) / 3})), (-1, third(mul(dt, {10: 1, 7: v})))
    )
    dv = add((1, mul(dh, {5: 1, 3: 7 * h / 3})), (-1, third(mul(dt, {9: 1, 7: h}))))
    cols = [du, mul(dt, {6: 1}), mul(dt, {5: 1}), mul(dt, {3: 1}), dv]
    for block, lower in [(dm, 1), (dr, 2), (dn, 1), (dk, 1)]:
        cols.extend(mul(block, k) for k in V[lower:5])
    cols.extend([mul(G, E), mul(G, Q0)])
    for block in (G, F):
        cols.extend(mul(block, k) for k in V)
    cols.extend([T, H])
    assert len(cols) == 36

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
    h, v, k = x[0], x[4], x[21]
    if k.p[0] <= nrm(k.p.right_shift(1)) + r:
        return False
    guard = (4 * h * (77 * v - 14 * a) + 9 * c).scaled(2)
    bound = 4 * r * (77 * (nrm(h.p) + nrm(v.p) + r) + 14 * nrm(a.p))
    return abs(guard[0]) > nrm(guard.right_shift(1)) + bound


def unpack(data):
    d, mode, u, l, r, seed = data
    assert 2 <= d <= 19 and u != 0 and len(seed) == 36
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
    return Grid(DIM, model, unpack, guard).test(data)


def check_columns():
    # Exact consistency check at an integer point. Take a formal directional
    # derivative down every input column and check the high slots as well.
    w = (6, Ring(5 * W), Ring(-3 * W), Ring(7 * W))
    z = [(i * i + 4 * i + 1) % 13 - 6 for i in range(37)]
    x = [Ring(t * W) for t in z]
    _, J = model(x, w, True)
    for j, i in enumerate([*range(5), *range(6, 37)]):
        y = x.copy()
        y[i] = Ring(Poly([z[i] * W, W]))
        out = model(y, w, raw=True)
        for k, want in [(44, 1), (43, 0), (42, 0), (41, 5), (39, -3)]:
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
        "--file", type=Path, default=Path(__file__).with_name("odd-even44.json")
    )
    ap.add_argument("--jobs", type=int, default=1)
    args = ap.parse_args()
    check_columns()
    rows = json.loads(args.file.read_text(encoding="ascii"))
    assert len(rows) == 93
    for row in rows:
        assert len(row) == 6 and all(type(x) is int for x in [*row[:5], *row[-1]])
        unpack(row)
    for d in range(2, 20):
        for mode in range(-2, 3):
            edges = sorted((l, r) for i, m, u, l, r, x in rows if (i, m) == (d, mode))
            if abs(mode) == 2:
                assert edges == [(0, 0)]
            else:
                assert edges[0][0] == (0 if mode else -STEP) and edges[-1][1] == STEP
                assert all(r == l1 for (_, r), (l1, _) in itertools.pairwise(edges))
    print("Exact directional derivative and high slots checked at the test point")
    print("All 18 values of d and all five signed parameter charts covered")
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        scores = list(pool.map(test, rows))
    for d in range(2, 20):
        sc = [y for row, y in zip(rows, scores, strict=True) if row[0] == d]
        print("d", d, "records", len(sc), "max score times 1e9 <=", max(sc))
    print("PASS", len(scores), "records, max score times 1e9 <=", max(scores))


if __name__ == "__main__":
    main()
