"""Calibration in two J44BC chambers using its same six certified root boxes."""

import itertools
from pathlib import Path
from runpy import run_path

from flint import fmpq as Q

if not __debug__:
    raise RuntimeError("Enable assertions")
bc = run_path(
    str(Path(__file__).resolve().parents[1] / "J44BC" / "verify-transfer-protection.py")
)
A, B = bc["A"], bc["B"]
centers = [
    (-45467406007, 114603559938),
    (-17485018380, 44324352749),
    (50809216213, 18157584642),
    (76716831001, 95463514826),
    (85758673449, -14885216865),
    (113099047060, 17411611845),
]


def score(t):
    y = bc["yu"]([0, 1, 0, 1] + [0] * 11 + [t])
    _f, _s, _w, D, _j, J, h, T, R, (D0, _h0, _R0) = bc["solve"](y)
    assert D0 < 0
    acc = {1: 2, -1: 2}
    table = []
    left = {1: 0, -1: 0}
    right = {1: 2, -1: 2}
    slice0 = bc["P"]([D.to_dict().get((i, 0), 0) for i in range(7)])
    endpoints = [None, Q(-1)] + [Q(i, 8) for i in range(9)] + [None]
    assert all(slice0(x) < 0 for x in endpoints[1:-1])
    assert all(bc["trans"](slice0, a, b) == 0 for a, b in itertools.pairwise(endpoints))
    assert slice0.degree() == 6 and slice0.leading_coefficient() < 0
    for a, b in centers:

        def sg(F, a=a, b=b):
            r = Q(1, 10**10)
            v = F.compose(Q(b, 10**11) + r * B, Q(a, 10**11) + r * A)
            c = v.to_dict().get((0, 0), Q(0))
            assert sum(abs(x) for x in (v - c).coeffs()) < abs(c)
            return bc["sign"](c)

        u, e, g, l = map(sg, (J, T, h, R))
        table.append((g, u, e, l))
        assert abs(a) > 100
        if t == -1 and a > 0:
            assert e == 1 and l == g
        if e * g * l < 0:
            acc[g] += 2 * g * u
            (left if a < 0 else right)[g] += 2 * g * u
    print("Y15 =", t, "signs (h,J,T,R)", table, "degrees", acc)
    print("A<0", left, "A>0", right)
    if t == -2:
        assert left == {1: 0, -1: -2} and right == {1: 0, -1: 2}
    return acc[1], acc[-1]


assert score(-2) == (0, 0)
assert score(-1) == (2, 2)
assert score(0) == (2, 2)
assert score(2) == (2, 0)
