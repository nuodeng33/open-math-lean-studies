"""Exact rescalings on the quartic wall, and two additional interval checks."""

import json
from pathlib import Path

from flint import arb, ctx
from flint import fmpq as Q
from flint import fmpq_poly as Poly

from quartic_axis44 import test
from quartic_physical44 import physical


def expanded(coeff_poly, t, X):
    orig = coeff_poly
    blocks = []
    for _ in range(12):
        coeff_poly, rem = divmod(coeff_poly, t)
        blocks.append([rem[i] for i in range(4)])
    assert not coeff_poly
    assert blocks[11] == [1, 0, 0, 0]
    assert blocks[10] == [0, 0, 0, 0]
    assert (
        sum(
            sum(value * X**i * t**j for i, value in enumerate(row))
            for j, row in enumerate(blocks)
        )
        == orig
    )
    return blocks


def conversion(index):
    X = Poly([0, 1])
    t = X**4 + Q(index - 1, 7) * X**2 + Q(2 - index, 11) * X + Q(index + 5, 13)
    raw = (
        Poly(
            [Q(((i + index) ** 2 + 2 * i) % 23 - 11, i + index + 1) for i in range(40)]
        )
        + t**11
    )
    a = raw[42] / 11
    b = raw[41] / 11
    c = (raw[40] - 55 * a * a) / 11
    assert t == X**4 + a * X**2 + b * X + c
    blocks = expanded(raw, t, X)
    assert blocks[9][3] == raw[39] - Q(10, 11) * raw[42] * raw[41]
    q = Q(index % 9 + 1, 7)
    N = q**3
    tau = Q(2 - index, 7) or Q(1, 3)
    U = tau * X / q**2
    l = t / N
    assert (
        U**4
        == tau**4 * l / q**5
        - a * tau**2 * U**2 / q**4
        - b * tau**3 * U / q**6
        - c * tau**4 / q**8
    )
    coeff = [
        sum(row[i] * U**i / (tau**i * q ** (33 - 3 * j - 2 * i)) for i in range(4))
        for j, row in enumerate(blocks)
    ]
    assert sum(cc * l**j for j, cc in enumerate(coeff)) == raw / N**11
    s = Q(index + 1, 13)
    target = t**11 + s * ((X + X**2) * t**10 + X**2 * t**9)
    assert target[39] - Q(10, 11) * target[42] * target[41] == -Q(10, 11) * s * s
    return t, X


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    ctx.prec = 180
    cube = json.loads(
        Path(__file__).with_name("quartic-b8-44.json").read_text(encoding="ascii")
    )
    assert [row[0] for row in cube] == [-1, 1]
    for sig, x in cube:
        w = [sig * int(i == 34) + 4 * int(i == 39) for i in range(3, 43) if i != 4]
        score, guard = test([arb(v) / 10**14 for v in x], w)
        assert score < arb("1e-15") and guard > arb("0.01")
        print("B8", sig, "score", score.str(6), "guard", guard.str(6))
    mixed = json.loads(
        Path(__file__).with_name("quartic-mixed44.json").read_text(encoding="ascii")
    )
    assert len(mixed) == 57
    for idx, (_, _, _, x) in enumerate(mixed):
        t, X = conversion(idx)
        physical([Q(v, 10**14) for v in x], X, t)
    print(
        "57 basis conversions, exact ordinary products and transverse-direction examples passed."
    )


if __name__ == "__main__":
    run()
