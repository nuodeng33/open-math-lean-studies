"""The three reference third spaces. Run next to odd_six_arb.py."""

from pathlib import Path

from flint import arb, ctx

import odd_six_arb as old

if not __debug__:
    raise RuntimeError("enable assertions")
ctx.prec = 256


def data(key, x):
    residual, replaced, J, free = old.evaluate("A", x, tau=int(key != 0))
    if key:
        residual[old.slots.index(29), 0] = free
        residual[old.slots.index(27), 0] += 1
        residual[old.slots.index(30), 0] -= key // 30
        return residual, J, free
    return residual, replaced, free


def verify(key, raw):
    assert key in (-30, 0, 30) and len(raw) == 27
    x = [arb(z) / (10**11 if key else 10**16) for z in raw]
    for _ in range(5):
        y, J, _ = data(key, x)
        x = [(a - b).mid() for a, b in zip(x, J.solve(y).entries(), strict=True)]
    y, J, _ = data(key, x)
    P = J.inv().mid()
    radius = arb(2) ** -76
    box = [a + arb(0, radius) for a in x]
    _, J0, a = data(key, box)
    assert all(abs(q) < radius / 4 for q in (P * y).entries())
    assert all(
        sum(abs(t) for t in row) < arb(1) / 4
        for row in (old.identity - P * J0).tolist()
    )
    if not key:
        full = old.evaluate("A", box)[2]
        D = old.evaluate("A", x)[2].inv().mid()
        assert all(
            sum(abs(t) for t in row) < arb(1) / 4
            for row in (old.identity - D * full).tolist()
        )
    assert all(0 not in t for t in old.guards("A", box))
    h, B = box[:2]
    if key:
        assert arb(1) / 2 < abs(B) < 1 and 1 < abs(h) < 3
    else:
        assert abs(B) < 3 and abs(h) > 3 and abs(a) > 8
    print("case", key, "h,B,row 29:", h.str(10), B.str(10), a.str(10))


if __name__ == "__main__":
    g = Path(old.__file__).resolve().parent
    old_line = (
        (g / "odd-six-seeds.txt").read_text(encoding="ascii").splitlines()[0].split()
    )
    assert old_line[0] == "A"
    verify(0, list(map(int, old_line[1:])))
    path = g.parent / "degree32" / "function-field-abc" / "J15" / "axis-seeds.txt"
    seen = []
    for line in path.read_text(encoding="ascii").splitlines():
        row = line.split()
        if row[0] == "A" and abs(int(row[1])) == 30:
            seen.append(int(row[1]))
            verify(int(row[1]), list(map(int, row[2:])))
    assert sorted(seen) == [-30, 30]
    print("PASS: independent regular reference inverses and third-space bounds.")
