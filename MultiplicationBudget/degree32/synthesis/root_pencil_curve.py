"""Guard-free curve over a fixed monic degree-31 factor, for A, B, C.

curve() returns the 24 residual coefficients in the ordinary power basis
and the unique seven lower readouts. It uses only monic polynomial division.
"""

from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "inputs" / "contact"))
from verify_contact import add, coefficient, div_monic, evaluate, scale, wires


def curve(bank, h):
    assert len(h) == 32 and h[-1] == 1
    _, rem = div_monic(bank[-1], h)
    lower = bank[:-1]
    pivot = [len(b)-1 for b in lower]
    assert pivot == sorted(set(pivot))
    readout = [0]*len(lower)
    for j in reversed(range(len(lower))):
        c = -coefficient(rem, pivot[j])
        readout[j] = c
        rem = add(rem, scale(lower[j], c))
    residual = {j: coefficient(rem, j) for j in range(31) if j not in pivot}
    assert len(residual) == 24
    return readout, residual


def main():
    g = Fraction(1, 4)
    shape = [Fraction((7*j+3) % 11 - 5, 2) for j in range(24)]
    for cls in "ABC":
        for gs, shape_s in [(g, shape), (0, [0]*24)]:
            bank = wires(cls, gs, shape_s)
            expected = [0, 2, -3, 5, -7, 11, -13]
            t = Fraction(-3, 2)
            p = bank[-1]
            for f, c in zip(bank[:-1], expected):
                p = add(p, scale(f, c))
            expected[0] = -evaluate(p, t)
            p = add(p, [expected[0]])
            h, rem = div_monic(p, [-t, 1])
            assert not rem and h[30]-8*gs == t
            weights, residual = curve(bank, h)
            assert weights == expected and not any(residual.values())
            altered = add(h, [0]*23+[1])
            _, residual = curve(bank, altered)
            assert any(residual.values())
        print(cls, "24 monic residuals; rational and zero-shape round trips passed")


if __name__ == "__main__":
    main()
