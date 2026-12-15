"""Check simultaneous rank 41 at triples over the same A target.
Requires the J14 verifier and python-flint 0.9.0. No external input data.
"""

import runpy
from itertools import combinations
from pathlib import Path

from flint import arb, arb_mat, ctx, fmpq_mat
from flint import fmpq as Q

if not __debug__:
    raise RuntimeError("Enable assertions")
ctx.prec = 320
data = runpy.run_path(
    str(Path(__file__).resolve().parents[1] / "J14" / "verify-j14-a-two-cones.py")
)
seeds = [d for d, _ in data["seeds"] if d[0] == 1]
slots = [3, *range(5, 23), 24]
W = [0, 1, 2, 3, 4, 5, 6, 8]


def flag_columns(t):
    A, B, c, d, f, t6, t5, t3, a, b, om, al = t[:12]
    q, j, n4, n2, n1 = t[20:25]
    D = [0, 0, 0, c, 0, B, A, 0, 1]
    T = [0, 0, 0, t3, 0, t5, t6, c + A * f + B * d - 2 * A * B, 0, f, d, 0, 1]
    e = [0, b, a, 0, 1]

    def mul(u, v):
        x = [0] * (len(u) + len(v) - 1)
        for j, a in enumerate(u):
            for k, b in enumerate(v):
                x[j + k] += a * b
        return x

    def add(*us):
        return [sum(x[j] for x in us if j < len(x)) for j in range(max(map(len, us)))]

    M = add(
        mul(add(T, [om * x for x in D]), e),
        [al * x for x in T],
        t[19:12:-1] + [0, t[12]],
    )
    N = add([q * x for x in T], [j * x for x in D], [0, n1, n2, 0, n4])
    cols = (
        [[0] * k + M for k in W]
        + [T, D]
        + [mul(N, u) for u in [T, D, [0, 1], [0, 0, 1], [0, 0, 0, 0, 1]]]
    )
    return [[(col[j] if j < len(col) else 0) for col in cols] for j in slots]


def data_box(seed):
    delta = Q(1, 10**28)
    v, D, _sg, ab = data["witness"](seed, delta)
    rows = D.inv().tolist()
    w = [max(Q(1, 1000), sum(map(abs, u))) for u in rows]
    w = [Q((z * 10**6).p // (z * 10**6).q + 1, 10**6) for z in w]
    return v, [arb(z, 2 * delta * y) for z, y in zip(v, w)], ab


def joined(three):
    a, b, c = map(flag_columns, three)
    z = [0] * 15
    k = slots.index(15)
    return (
        [u + [-x for x in h] + z for u, h in zip(a, b)]
        + [u + z + [-x for x in h] for u, h in zip(a, c)]
        + [a[k] + z + z]
    )


def check():
    assert len(seeds) == 4
    boxes = list(map(data_box, seeds))
    for x, y in combinations(boxes, 2):
        a, b = x[2], y[2]
        assert a[1] < b[0] or b[1] < a[0]
    for indices in combinations(range(len(seeds)), 3):
        V = fmpq_mat(joined([boxes[i][0] for i in indices]))
        W = V.transpose()
        right = W * (V * W).inv()
        interval = arb_mat(joined([boxes[i][1] for i in indices]))
        correction = interval * arb_mat(right)
        bounds = [
            sum(abs(b - int(i == j)) for j, b in enumerate(row))
            for i, row in enumerate(correction.tolist())
        ]
        assert all(b < arb("1e-5") for b in bounds)
        print("rank 41 for +16 triple", indices, "all row errors < 1e-5")


if __name__ == "__main__":
    check()
