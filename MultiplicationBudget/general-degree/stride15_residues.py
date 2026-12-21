"""Ranks of old register residues on the certified boxes."""

import json
from pathlib import Path

from dyadic_chart import J0, J1, UNIT, Box, Jet, Poly, dot, propose_inverse, refine
from stride15 import extend, parameters


def power(h):
    return Poly([J0] * h + [J1])


def defect(W):
    h = len(W)
    G = [[f[i].v for i in range(h)] for f in W]
    inverse = propose_inverse(G)
    size = 0
    for i, row in enumerate(inverse):
        norm = 0
        for j, col in enumerate(zip(*G, strict=True)):
            c, r = dot(row, col)
            norm += abs(c - UNIT**2 * int(i == j)) + r
        size = max(size, norm)
    return size


def register_box(data):
    seed, fixed = parameters(data)
    z = refine(lambda x: extend(x, fixed), seed, 3)
    e = data["bounds"][0]
    x = [Jet(Box(b, UNIT >> e), {}) for b in z]
    _, D, _, W, prior = extend(x, fixed, registers=True)
    return W + prior, D


if __name__ == "__main__":
    data = json.loads(
        Path(__file__).with_name("stride15-seeds.json").read_text(encoding="utf8")
    )
    for r in (130, 145, 160):
        W, D = register_box(data[str(r)])
        checks = {
            130: [[D, power(3)]],
            145: [[D], [D, power(3)]],
            160: [[], [D], [D, power(3)], [D, power(3), power(9)]],
        }
        for extra in checks[r]:
            V = W + extra
            n = defect(V)
            if n << 25 >= UNIT**2:
                raise ArithmeticError("insufficient residue rank bound")
            print(
                "r",
                r,
                "extra degrees",
                [len(f.c) - 1 for f in extra],
                "mod X^",
                len(V),
                "defect < 2^-25",
            )
    print("PASS")
