"""Eliminate all remaining even antichain profiles from a six-product gap."""

from fractions import Fraction
from math import comb
from pathlib import Path

from appell_32 import bound
from dyadic_chart import J1, UNIT, Box, Jet, Poly, refine, verify
from odd_six import chart, slots

pairs = [
    (4, 6, 2),
    (6, 8, 2),
    (6, 8, 3),
    (6, 10, 2),
    (8, 10, 2),
    (8, 12, 2),
    (10, 12, 2),
]


def spectrum(h, p, L):
    g = Fraction(1)
    a = Fraction(comb(32, h), comb(p, h))
    t = {}
    for i in range(1, L + 1):
        g *= Fraction(comb(p * i, (i - 1) * h), comb(p * i, i * h) * i)
        t[32 - i * h] = g * comb(32, i * h) / a**i
    return t


if not __debug__:
    raise RuntimeError("enable assertions")


def check(h, p, L):
    path = (
        Path(__file__).resolve().parents[1]
        / "degree32"
        / "function-field-abc"
        / "J15"
        / "axis-seeds.txt"
    )
    seed = next(
        [int(w) * UNIT // 10**11 for w in words[2:]]
        for words in (
            line.split() for line in path.read_text(encoding="ascii").splitlines()
        )
        if words[:2] == ["A", str(32 - h)]
    )
    assert len(seed) == len(slots) == 27
    t = spectrum(h, p, L)
    assert t[32 - h] == 1
    targets = [bound(t.get(i, Fraction())) for i in slots]

    def circuit(x):
        z, _ = chart("A", x, J1)
        return Poly([c - y for c, y in zip(z, targets, strict=True)] + [J1])

    center = refine(circuit, seed, 10)
    box = [Jet(Box(w, UNIT >> 64), {}) for w in center]
    _, guards = chart("A", box, J1)
    assert all(abs(g.v.c) - g.v.r > UNIT >> 20 for g in guards)
    print("h,p,length", h, p, L, "active coefficients", list(map(str, t.values())))
    verify(circuit, center, 64, 32, 110, 2)
    assert (UNIT >> 110) + (UNIT >> 66) < UNIT >> 64


if __name__ == "__main__":
    for h, p, L in pairs:
        check(h, p, L)
    print("PASS: seven profiles from four existing axis seeds.")
