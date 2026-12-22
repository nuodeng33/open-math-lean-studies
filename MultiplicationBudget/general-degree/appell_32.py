"""The surviving constant-coefficient differential flows at degree 32."""

from fractions import Fraction
from math import factorial
from pathlib import Path

from dyadic_chart import J1, UNIT, Box, Jet, Poly, refine, verify
from odd_six import chart, slots

if not __debug__:
    raise RuntimeError("enable assertions")


def bound(q):
    y = UNIT * q
    a = int(y // 1)
    return Jet(Box(a, int(y != a)), {})


def check(line):
    tag, *data = line.split()
    h, sign, b, *seed = map(int, data)
    assert len(seed) == len(slots) == 27 and tag in ("A", "B")
    assert sign in (-1, 1) and b == (6 if h == 2 else 1)
    # Coefficients of exp(v partial^h)X^32, evaluated exactly.
    v = Fraction(sign * b * factorial(32 - h), factorial(32))
    t = {
        32 - i * h: v**i * factorial(32) / (factorial(i) * factorial(32 - i * h))
        for i in range(32 // h + 1)
    }
    assert t[32] == 1 and t[32 - h] == sign * b
    targets = [bound(t.get(i, Fraction())) for i in slots]

    def f(x):
        z, _ = chart(tag, x, J1)
        return Poly([c - y for c, y in zip(z, targets, strict=True)] + [J1])

    center = refine(f, [h0 * UNIT // 10**16 for h0 in seed], 6)
    box = [Jet(Box(w, UNIT >> 75), {}) for w in center]
    _, guards = chart(tag, box, J1)
    assert all(abs(g.v.c) - g.v.r > UNIT >> 18 for g in guards)
    print("flow", h, "sign", sign, "chart", tag, flush=True)
    verify(f, center, 75, 40, 106, 2)
    assert (UNIT >> 106) + (UNIT >> 77) + (UNIT >> 80) < UNIT >> 75
    return h, sign


if __name__ == "__main__":
    source = Path(__file__).with_name("appell-32-seeds.txt")
    assert [
        check(line) for line in source.read_text(encoding="ascii").splitlines()
    ] == [(i, s) for i in range(2, 14, 2) for s in (-1, 1)]
    print("PASS: both signs at all six required even orders.")
