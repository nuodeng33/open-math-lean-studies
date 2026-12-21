"""Uniform division on the common translation section.

Forward certificate with closed integer boxes. Run with assertions.
"""

import json
from pathlib import Path

from dyadic_chart import UNIT, Box, Jet, Poly, refine, verify
from typical_centers import CHARTS

if not __debug__:
    raise RuntimeError("enable assertions")


def center(n, quot):
    v = [0] * n + [1]
    if quot:
        for j in range(n - 1, -1, -1):
            v[j] = -sum(v[j + i] for i in (4, 7) if j + i <= n)
        for j in range(n):
            assert sum(v[j + i] for i in (0, 4, 7) if j + i <= n) == 0
    else:
        v[n - 4] = v[n - 7] = 1
    assert v[-2:] == [0, 1]
    return v


def check(n, quot, seed):
    v = center(n, quot)
    model = CHARTS[n]
    correction = Poly([Jet(Box((int(i == 3) - v[i]) * UNIT), {}) for i in range(n - 1)])

    def chart(z):
        return model.chart(z) + correction

    assert len(seed) == n - 1 and all(type(i) is int for i in seed)
    proposal = [i * (UNIT >> 46) for i in seed]
    z = refine(chart, proposal, 6)
    if n > 32:
        assert z[23] - (UNIT >> 76) > UNIT // 8192
    verify(chart, z, 76, 34, 130, 4)


def main():
    seeds = json.loads(Path(__file__).with_name("shared_orbits.json").read_text())
    for n, quot in [(32, True), (44, True), (44, False), (56, False)]:
        key = f"{n}-" + ("geom7" if quot else "p47")
        print(key)
        check(n, quot, seeds[key])
    print("PASS: four real regular limits for both directions of all three pairs")


if __name__ == "__main__":
    main()
