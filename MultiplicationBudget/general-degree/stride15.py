"""A sequence of degree-15 extension steps starting with the real degree-70 chart."""

import json
from pathlib import Path

from dyadic_chart import UNIT, Box, Jet, linear, refine, verify
from nine70 import base_and_registers


def parameters(record):
    seed = [int(v) * UNIT // 10**17 for v in record["seed"]]
    fixed = [Jet(Box(int(v) * UNIT // 10**17), {}) for v in record["fixed"]]
    return seed, fixed


def extend(z, fixed, registers=False):
    Y, D, V, W = base_and_registers(z[:70])
    if (len(z) - 70) % 15:
        raise ValueError("incomplete extension")
    prev = []
    k = 0
    for i in range(70, len(z), 15):
        T = D + linear(z[i : i + 6], V)
        U = (
            Y * T
            + linear(z[i + 6 : i + 15], W)
            + linear(fixed[k : k + len(prev)], prev)
        )
        k += len(prev)
        prev.append(Y)
        Y = U
    if k != len(fixed):
        raise ValueError("unexpected number of earlier readouts")
    if registers:
        return Y, D, V, W, prev
    return Y


def check(record, degree):
    seed, fixed = parameters(record)
    if len(seed) != degree:
        raise ValueError("wrong seed length")

    def chart(z):
        return extend(z, fixed)

    center = refine(chart, seed, 3)
    e = record["bounds"][0]
    if min(center[22], center[44]) - (UNIT >> e) <= UNIT // 256:
        raise ArithmeticError("real splitting guard failed")
    print("both squared spacings > 1/256 on the box")
    verify(chart, center, *record["bounds"])
    print("PASS")


if __name__ == "__main__":
    records = json.loads(
        Path(__file__).with_name("stride15-seeds.json").read_text(encoding="utf8")
    )
    for key, data in records.items():
        check(data, int(key))
