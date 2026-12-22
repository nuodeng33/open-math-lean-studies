"""Distinct third spaces in the fifth and seventh vertical sectors."""

from pathlib import Path

from flint import arb, arb_mat, ctx

import odd_flag_reverse as high
import odd_six_arb as low

if not __debug__:
    raise RuntimeError("enable assertions")
ctx.prec = 320
g = Path(high.__file__).resolve().parent


def records():
    for line in (g / "odd-six-seeds.txt").read_text(encoding="ascii").splitlines():
        t, *nums = line.split()
        yield t, 5, 23 if t == "A" else 19, 1, 16, list(map(int, nums))
    for line in (g / "odd-flag-seeds.txt").read_text(encoding="ascii").splitlines():
        t, s, *nums = line.split()
        yield t, 5, 24, int(s), 15, list(map(int, nums))
    for line in (
        Path(__file__)
        .with_name("mixed-vertical.txt")
        .read_text(encoding="ascii")
        .splitlines()
    ):
        t, f, s, *nums = line.split()
        yield t, 5, int(f), int(s), 16, list(map(int, nums))
    for line in (g / "seventh-drop-seeds.txt").read_text(encoding="ascii").splitlines():
        n, s, *nums = map(int, line.split())
        f = 19 if n == 32 or (n == 44 and s < 0) else 24
        yield "B" if n == 32 else str(n), 7, f, -1, 16, nums


def verify(t, drop, fixed, sign, scale, raw):
    n = 32 if t in "ABC" else int(t)
    slots = low.slots if n == 32 else list(range(n - 1))
    m = len(slots)
    assert len(raw) == m and abs(sign) == 1
    b = slots.index(n - 3)

    def evaluate(z, tau=0):
        if n == 32:
            y, _, J, a = low.evaluate(t, z, tau)
            y[b, 0] = a
            guards = low.guards(t, z)
        else:
            y, J, h, _ = high.evaluate(z, tau)
            guards = [h, z[14]]
        y[slots.index(n - 5), 0] += 1
        y[slots.index(n - drop), 0] -= 1
        return y, J, guards

    x = [arb(q) / 10**scale for q in raw]
    for _ in range(5):
        y, J, _ = evaluate(x)
        y[b, 0] = x[fixed] - sign
        for j in range(m):
            J[b, j] = int(j == fixed)
        x = [(a - d).mid() for a, d in zip(x, J.solve(y).entries(), strict=True)]
    y, J, _ = evaluate(x)
    a = y[b, 0].mid()
    P = J.inv().mid()
    eye = arb_mat([[int(i == j) for j in range(m)] for i in range(m)])
    R = arb(2) ** -80
    box = [q + arb(0, R) for q in x]
    tau = arb(0, arb(2) ** -170)
    y, _, _ = evaluate(x, tau)
    y[b, 0] -= a
    _, J, guards = evaluate(box, tau)
    assert all(abs(q) > arb(2) ** -20 for q in guards)
    if n > 32:
        assert box[14] > 0
    assert all(abs(q) < R / 4 for q in (P * y).entries())
    assert all(sum(map(abs, v)) < 2**30 for v in P.tolist())
    assert all(sum(map(abs, v)) < arb(1) / 4 for v in (eye - P * J).tolist())
    assert R / 4 + 2**30 * arb(2) ** -112 + R / 4 < R
    h = box[0]
    B = box[{32: 1, 44: 31, 56: 41}[n]]
    assert 0 not in h and 0 not in B and arb(1) / 32 < abs(a) < 10
    inv = a**5 * h**3 / B**2 if drop == 5 else abs(a) ** 7 * h**6 / B**4
    assert abs(inv) > arb(2) ** -80
    print(t, drop, a.str(10), inv.str(10))
    return a, inv


if __name__ == "__main__":
    high.check_prefix()
    labels = []
    values = {5: [], 7: []}
    for row in records():
        a, I = verify(*row)
        tag, drop = row[:2]
        labels.append((tag, drop, int(drop == 7 and a < 0)))
        assert all(0 not in I - q for q in values[drop])
        values[drop].append(I)
    expected = [(t, 5, 0) for t in ("A", "B", "C", "44", "56")] * 2 + [
        (t, 7, i) for t in ("B", "44", "56") for i in (0, 1)
    ]
    assert sorted(labels) == sorted(expected)
    print("PASS: separation in both vertical sectors")
