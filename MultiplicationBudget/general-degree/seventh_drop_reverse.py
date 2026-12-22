"""Original products for the sixth and seventh drop comparison, Arb check."""

from pathlib import Path

from flint import arb, arb_mat, ctx

import odd_flag_reverse as high
import odd_six_arb as low

if not __debug__:
    raise RuntimeError("enable assertions")

ctx.prec = 320


def chart(n, x, omega):
    if n == 32:
        f, _, J, a = low.evaluate("B", x, omega)
        f[low.slots.index(29), 0] = a
        guards = low.guards("B", x)
        slots = low.slots
    else:
        f, J, d, _ = high.evaluate(x, omega)
        guards = [d, x[14]]
        slots = list(range(n - 1))
    f[slots.index(n - 5), 0] += 1
    f[slots.index(n - 7), 0] -= 1
    return f, J, guards


def test(row):
    n, side, *seed = map(int, row.split())
    slots = low.slots if n == 32 else list(range(n - 1))
    beta = slots.index(n - 3)
    fixed = 19 if n == 32 or (n == 44 and side == -1) else 24
    assert len(seed) == len(slots)
    x = [arb(v) / 10**16 for v in seed]
    for _ in range(5):
        f, J, _ = chart(n, x, arb(0))
        f[beta, 0] = x[fixed] + 1
        for i in range(len(x)):
            J[beta, i] = int(i == fixed)
        x = [(v - e).mid() for v, e in zip(x, J.solve(f).entries(), strict=True)]
    f, J, _ = chart(n, x, arb(0))
    a = f[beta, 0].mid()
    assert arb(1) / 32 < side * a < 8
    B = J.inv().mid()
    eye = arb_mat([[int(i == j) for i in range(len(x))] for j in range(len(x))])
    r = arb(2) ** -80
    omega = arb(0, arb(2) ** -170)
    f, _, _ = chart(n, x, omega)
    f[beta, 0] -= a
    _, J, guards = chart(n, [v + arb(0, r) for v in x], omega)
    assert all(abs(v) > arb(2) ** -18 for v in guards)
    if n > 32:
        assert guards[1] > 0
    assert all(abs(v) < r / 4 for v in (B * f).entries())
    assert all(sum(map(abs, v)) < 2**30 for v in B.tolist())
    assert all(sum(map(abs, v)) < arb(1) / 4 for v in (eye - B * J).tolist())
    assert r / 4 + 2**30 * arb(2) ** -112 + r / 4 < r
    print(
        n,
        side,
        "higher odd coefficient",
        a.str(12),
        "radius 2^-80, range 2^-170, target 2^-112",
    )
    return n, side


if __name__ == "__main__":
    high.check_prefix()
    rows = (
        Path(__file__)
        .with_name("seventh-drop-seeds.txt")
        .read_text(encoding="ascii")
        .splitlines()
    )
    assert [test(row) for row in rows] == [
        (n, s) for n in [32, 44, 56] for s in [1, -1]
    ]
    print("PASS: independent checks at both signs for all three degrees.")
