"""Two-sided contact exclusions in three budgets, using integer enclosures only."""

from pathlib import Path

from dyadic_chart import J0, J1, UNIT, Box, Jet, Poly, refine, verify
from odd_flag import raw
from odd_six import chart
from odd_six import slots as six

if not __debug__:
    raise RuntimeError("enable assertions")


def certify(row):
    n, sign, *z = map(int, row.split())
    indices = six if n == 32 else list(range(n - 1))
    assert len(z) == len(indices)
    beta, chi = indices.index(n - 3), indices.index(n - 7)
    pos = 19 if n == 32 or (n == 44 and sign < 0) else 24

    def mapping(x, tau):
        if n == 32:
            return chart("B", x, tau)
        y, guard = raw(x, tau)
        return y.c[:-2], [x[14], guard]

    def system(x):
        f, _ = mapping(x, J0)
        f[beta] = x[pos] + J1
        f[chi] = f[chi] - J1
        return Poly([*f, J1])

    center = refine(system, [q * UNIT // 10**16 for q in z], 6)
    nums, guards = mapping([Jet(Box(t), {}) for t in center], J0)
    a = nums[beta].v.c
    assert UNIT // 32 < sign * a < 8 * UNIT
    print(n, sign, "scaled beta numerator", a, "scale entry", pos)
    print("guard sizes times 2^224:", *[g.v.c for g in guards])
    # Verify the full target, dropping no odd row.
    tau = Jet(Box(0, UNIT >> 150), {})

    def full(x):
        f, _ = mapping(x, tau)
        f[beta] = f[beta] - Jet(Box(a), {})
        f[chi] = f[chi] - J1
        return Poly([*f, J1])

    box = [Jet(Box(t, UNIT >> 64), {}) for t in center]
    _, guards = mapping(box, tau)
    assert all(abs(g.v.c) - g.v.r > UNIT >> 18 for g in guards)
    if n > 32:
        assert guards[0].v.c > 0
    vslot = {32: 1, 44: 31, 56: 41}[n]
    assert all(abs(box[i].v.c) - box[i].v.r > UNIT >> 8 for i in [0, vslot])
    print(
        "Signs of normalized H6 and H5:",
        1 if box[0].v.c > 0 else -1,
        1 if box[vslot].v.c > 0 else -1,
    )
    verify(full, center, 64, 30, 100, 2)
    assert (UNIT >> 100) + (UNIT >> 66) + (UNIT >> 66) < UNIT >> 64
    print("PASS: signed parameter through 2^-150, all target rows through 2^-96.")
    return n, sign


if __name__ == "__main__":
    lines = (
        Path(__file__)
        .with_name("seventh-drop-seeds.txt")
        .read_text(encoding="ascii")
        .splitlines()
    )
    assert [certify(row) for row in lines] == [
        (n, s) for n in [32, 44, 56] for s in [1, -1]
    ]
