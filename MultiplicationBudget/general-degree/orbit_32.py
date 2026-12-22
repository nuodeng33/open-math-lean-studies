"""Uniform input for the degree-32 diagonal rigidity theorem."""

from pathlib import Path

from dyadic_chart import J0, J1, UNIT, Box, Jet, Poly, refine, verify
from odd_six import chart, slots

if not __debug__:
    raise RuntimeError("enable assertions")


def check(line, sign=None):
    tag, *data = line.split()
    j, sg, amplitude, *seed = map(int, data)
    assert len(seed) == len(slots) == 27
    assert tag in ("A", "B", "C") and sg in (1, -1) and amplitude == 1
    beta, axis = slots.index(29), slots.index(32 - j)
    fix = 23 if tag == "A" else 19

    def proposal(x):
        z, _ = chart(tag, x, J0)
        z[beta] = x[fix] - Jet(Box(sg * UNIT), {})
        z[axis] = z[axis] - J1
        return Poly(z + [J1])

    c = refine(proposal, [t * UNIT // 10**16 for t in seed], 6)
    vals = chart(tag, [Jet(Box(v), {}) for v in c], J0)[0]
    a = vals[beta].v.c
    assert UNIT >> 12 < abs(a) < UNIT << 12
    if sign is not None:
        assert sign in (-1, 1) and sign * a > 0
    box = [Jet(Box(t, UNIT >> 75), {}) for t in c]
    tau = Jet(Box(0, UNIT >> 165), {})
    guards = chart(tag, box, tau)[1]
    assert all(abs(g.v.c) - g.v.r > UNIT >> 18 for g in guards)

    def system(x):
        z, _ = chart(tag, x, tau)
        z[beta] = z[beta] - Jet(Box(a), {})
        z[axis] = z[axis] - J1
        return Poly(z + [J1])

    print("drop", j, "chart", tag, "beta numerator", a, flush=True)
    verify(system, c, 75, 40, 106, 2)
    assert (UNIT >> 106) + (UNIT >> 77) + (UNIT >> 80) < UNIT >> 75
    return j


if __name__ == "__main__":
    lines = Path(__file__).with_name("orbit-32-seeds.txt").read_text(encoding="ascii")
    assert [check(line) for line in lines.splitlines()] == list(range(9, 30, 2))
    print(
        "PASS: 11 angular directions, every target entry within 2^-120, |omega| <= 2^-165."
    )
