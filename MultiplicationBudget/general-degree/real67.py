"""Real monomial charts for the interior degrees at six and seven products.

The inputs are integers in the companion JSON. All proof inequalities
are dyadic interval calculations. Floating point only proposes a matrix.
"""

import json
from pathlib import Path

S = 1 << 174
RADIUS = 1 << 102
ZERO = (0, 0)
ONE = (S, S)


def plus(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[1], -a[0]


def mul(a, b):
    if a == ZERO or b == ZERO:
        return ZERO
    if a == ONE:
        return b
    if b == ONE:
        return a
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return min(p) // S, -(-max(p) // S)


def mag(a):
    return max(abs(z) for z in a)


def pairmul(a, b):
    return (mul(a[0], b[0]), plus(mul(a[0], b[1]), mul(a[1], b[0])))


def addto(f, g):
    return plus(f[0], g[0]), plus(f[1], g[1])


def shift(f, g, c):
    assert len(g) <= len(f)
    for i, v in enumerate(g):
        f[i] = addto(f[i], pairmul(c, v))


def coeffs(word, box, slot):
    zero = (ZERO, ZERO)
    one = (ONE, ZERO)
    W = {1: [zero, one]}
    moving = 0

    def lin(head):
        nonlocal moving
        h = W[head].copy()
        for d, h0 in W.items():
            if d < head:
                shift(h, h0, (box[moving], ONE if moving == slot else ZERO))
                moving += 1
        return h

    for a, b in word:
        assert a in W and b in W and a + b > max(W)
        F, G = lin(a), lin(b)
        p = [zero] * (a + b + 1)
        for j, v in enumerate(F):
            for k, w in enumerate(G):
                p[j + k] = addto(p[j + k], pairmul(v, w))
        assert p[-1] == one and p[0] == zero
        for d in reversed(W):
            scale, deriv = p[d]
            shift(p, W[d], (neg(scale), neg(deriv)))
            # The pivot row vanishes identically after this subtraction.
            p[d] = zero
        W[a + b] = p
    assert moving == len(box)
    return [p[i] for i in range(1, max(W)) if i not in W]


def preconditioner(columns):
    n = len(columns)
    mat = [
        [(c[j][0] + c[j][1]) / (2 * S) for c in columns]
        + [float(i == j) for i in range(n)]
        for j in range(n)
    ]
    for j in range(n):
        i = max(range(j, n), key=lambda i: abs(mat[i][j]))
        mat[j], mat[i] = mat[i], mat[j]
        mat[j] = [v / mat[j][j] for v in mat[j]]
        for i in range(n):
            if i != j:
                mat[i] = [a - mat[i][j] * b for a, b in zip(mat[i], mat[j])]
    return [[(round(S * u),) * 2 for u in row[n:]] for row in mat]


def dot(r, c):
    q = ZERO
    for u, v in zip(r, c, strict=True):
        q = plus(q, mul(u, v))
    return q


def certify(record):
    m, r, word, active, weights = record
    assert len(word) == m and sum(word[-1]) == r
    assert len(set(active)) == len(active) == r - m - 1
    assert all(0 <= j < len(weights) for j in active)
    assert all(type(w) is int for w in weights)
    mid = [w * (S >> 128) for w in weights]
    box = [
        (c - RADIUS, c + RADIUS) if j in active else (c, c) for j, c in enumerate(mid)
    ]
    vals = [v for v, _ in coeffs(word, [(c, c) for c in mid], -1)]
    assert len(vals) == len(active)
    cols = [[d for v, d in coeffs(word, box, j)] for j in active]
    R = preconditioner(cols)
    step = max(mag(dot(r0, vals)) for r0 in R)
    gap = max(
        sum(
            mag(plus(neg(dot(r0, c)), ONE if i == j else ZERO))
            for j, c in enumerate(cols)
        )
        for i, r0 in enumerate(R)
    )
    assert 4 * step < RADIUS and 4 * gap < S
    print(
        m,
        r,
        len(active),
        "step < 2^",
        step.bit_length() - 174,
        "defect < 2^",
        gap.bit_length() - 174,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    records = json.loads(
        Path(__file__).with_name("real67.json").read_text(encoding="utf-8")
    )
    expected = (
        [(5, r) for r in range(15, 18)]
        + [(6, r) for r in range(21, 29)]
        + [(7, r) for r in range(33, 41)]
    )
    assert [tuple(rec[:2]) for rec in records] == expected
    for record in records:
        certify(record)
    print("All 19 monic boxes certified.")
