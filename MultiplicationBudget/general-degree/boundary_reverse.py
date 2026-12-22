"""Independent actual two-product intervals at the uncentered degree-drop face."""

from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx

from seven_cubic_reverse import evaluate

if not __debug__:
    raise RuntimeError("enable assertions")


def certify(row):
    n, *raw = map(int, row.split())
    size = n - 1
    assert n in [44, 56] and len(raw) == size
    x = [arb(i) / 10**17 for i in raw]
    # Translate X^n + (3/2)X^(n-1) directly.
    variable = arb_poly([-arb(3) / (2 * n), 1])
    y = variable**n + variable ** (n - 1) * arb("1.5")
    offset = arb_mat([[int(i == 3) - y[i]] for i in range(size)])
    for _ in range(4):
        f, J = evaluate(x)
        step = J.solve(f + offset)
        x = [(a - b).mid() for a, b in zip(x, step.entries(), strict=True)]
    f, J = evaluate(x)
    C = J.inv()
    r = arb(2) ** -66
    ball = [v + arb(0, r) for v in x]
    assert ball[23] > arb(1) / 10
    _, K = evaluate(ball)
    I = arb_mat([[int(i == j) for i in range(size)] for j in range(size)])
    assert all(sum(map(abs, z)) < 2**20 for z in C.tolist())
    assert all(abs(e) < arb(2) ** -150 for e in (C * (f + offset)).entries())
    assert all(sum(map(abs, z)) < arb(1) / 8 for z in (I - C * K).tolist())
    assert arb(2) ** -150 + 2**20 * arb(2) ** -92 + r / 8 < r
    print(n, "actual factors, reverse pass, 2^-66 box, target radius 2^-92: PASS")
    return n


if __name__ == "__main__":
    ctx.prec = 288
    data = (
        Path(__file__).with_name("boundary-axes-seeds.txt").read_text(encoding="utf8")
    )
    assert [certify(row) for row in data.splitlines()] == [44, 56]
