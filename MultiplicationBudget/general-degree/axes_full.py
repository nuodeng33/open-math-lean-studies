"""Both tails of all lines. The polynomial formulas in seven_cubic and
eight_cubic subtract the reference cubic. Restore it before each test."""

from pathlib import Path

from dyadic_chart import UNIT, coefficient_boxes, dot, propose_inverse, refine
from eight_cubic import chart as c8
from seven_cubic import chart as c7
from seven_cubic import power

if not __debug__:
    raise RuntimeError("enable assertions")


def records(degree):
    path = Path(__file__).with_name(f"axes-{degree}.txt")
    data = {}
    indices = [3, *range(5, degree - 1)]
    for line in path.read_text(encoding="ascii").splitlines():
        j, s, *raw = map(int, line.split())
        assert len(raw) == degree - 1 and (j, s) not in data
        data[j, s] = raw
    assert set(data) == {(j, s) for j in indices for s in ((1,) if j % 2 else (-1, 1))}
    return data


def check(n, j, s, raw):
    chart = c7 if n == 44 else c8

    def residual(z):
        y = chart(z) + power(3)
        return y - power(j) if s == 1 else y + power(j)

    c = refine(residual, [v * UNIT // 10**17 for v in raw], 3)
    m = len(c)
    a = 68
    r = UNIT >> a
    assert c[23] > r
    f, J0 = coefficient_boxes(residual, c, 0)
    B = propose_inverse(J0)
    _, J = coefficient_boxes(residual, c, r)
    norm = max(sum(map(abs, b)) for b in B)
    cor = max(abs(q) + u for q, u in (dot(b, f) for b in B))
    df = 0
    for i, row in enumerate(B):
        d = 0
        for k, col in enumerate(zip(*J, strict=True)):
            v, e = dot(row, col)
            d += abs(int(i == k) * UNIT * UNIT - v) + e
        df = max(df, d)
    assert (
        m == n - 1 and norm < UNIT << 32 and (cor << 132) < UNIT**2 and 4 * df < UNIT**2
    ), (n, j, s, norm / UNIT, cor / UNIT**2, df / UNIT**2)
    return norm, cor, df, c[23] - r


def reverse(n, j, s, raw):
    from flint import arb, arb_mat, ctx

    from seven_cubic_reverse import evaluate

    ctx.prec = 320
    m = len(raw)
    center = [arb(x) / 10**17 for x in raw]
    offset = arb_mat([[int(i == 3) - s * int(i == j)] for i in range(m)])
    for _ in range(4):
        y, J = evaluate(center)
        d = J.solve(y + offset)
        center = [(x - r).mid() for x, r in zip(center, d.entries(), strict=True)]
    y, J = evaluate(center)
    B = arb_mat([[v.mid() for v in row] for row in J.inv().tolist()])
    err = B * (y + offset)
    box = [v + arb(0, arb(2) ** -68) for v in center]
    assert box[23] > 0
    _, J = evaluate(box)
    I = arb_mat([[int(i == k) for k in range(m)] for i in range(m)])
    assert all(abs(a) < arb(2) ** -132 for a in err.entries())
    assert all(sum(abs(a) for a in b) < arb(2) ** 32 for b in B.tolist())
    assert all(sum(abs(a) for a in b) < arb(1) / 4 for b in (I - B * J).tolist())


def certify(n):
    assert n in (44, 56)
    d = records(n)
    stats = []
    for (j, s), r in d.items():
        reverse(n, j, s, r)
        stats.append(check(n, j, s, r))
    print(
        n, "integer and reverse contractions", len(d), "cases,", n - 5, "active indices"
    )
    print(
        "Max norm, correction, derivative defect have strict upper bounds 2^k for k =",
        max(z[0] for z in stats).bit_length() - 224,
        max(z[1] for z in stats).bit_length() - 448,
        max(z[2] for z in stats).bit_length() - 448,
    )
    print(
        "Spacing square strictly positive. A lower bound is 2^k for k =",
        min(z[3] for z in stats).bit_length() - 225,
    )
    print("Both tests passed for every row. Uniform target radius 2^-102.")


if __name__ == "__main__":
    import sys

    for degree in list(map(int, sys.argv[1:])) or [44, 56]:
        certify(degree)
