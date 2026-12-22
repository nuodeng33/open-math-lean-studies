"""Independent rational substitution tests for the translated target windows."""

from math import comb
from random import Random

from adjoint_bounds import RANGES, SLOTS, A, B, D, Q, region, transform, window


def run():
    rand = Random(20261222)

    def choose(lo, hi, side=None):
        if side is not None:
            return (lo, hi)[side]
        return lo + (hi - lo) * Q(rand.randrange(1001), 1000)

    for mode in range(1, 1 + len(RANGES)):
        ds, ps, ss = region(mode)
        for step in range(9):
            side = (0, 1, None)[step % 3]
            _, _, r = window(mode)
            d = choose(*ds)
            s = choose(*ss, side)
            gamma = (-1) ** step
            Om = choose(-B, B)
            y = {}
            for j in SLOTS:
                m = (41 - j) // 2 if j % 2 else (44 - j) // 2
                limit = (A if j % 2 else 1) * D**m
                y[j] = choose(-limit, limit)
            y[40] = choose(*ps) * D**2
            rho = -d * s**2 / 22
            xi = Om * s**5
            raw = {j: y[j] * s ** (44 - j) * (gamma if j % 2 else 1) for j in SLOTS}

            def translate(values, u):
                return {
                    j: sum(
                        c * comb(l // 2, j // 2) * u ** ((l - j) // 2)
                        for l, c in values.items()
                        if l >= j and (l - j) % 2 == 0
                    )
                    for j in values
                }

            upper = {44: Q(1), 42: d * s**2, 41: s**3, 39: (Om + 20 * d / 22) * s**5}
            poly = translate({**raw, **upper}, rho)
            assert [poly[k] for k in (44, 42, 41, 39)] == [1, 0, s**3, xi]
            coords = translate({**raw, **upper}, rho - r)
            offset = translate({**{j: Q(0) for j in SLOTS}, 44: Q(1), 41: s**3}, -r)
            v = [rho, xi] + [coords[j] - offset[j] for j in SLOTS]
            v[2] += 462 * r * rho
            target = [rho, xi] + [poly[j] for j in SLOTS]
            assert target == [
                sum(a * z for a, z in zip(row, v, strict=True)) for row in transform(r)
            ]
            for phase in (None, side):
                c, d, _ = window(mode, phase)
                assert all(abs(a - b) <= h for a, b, h in zip(v, c, d, strict=True))
    print(
        "90 exact translated-target substitutions passed, including endpoint windows."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    run()
