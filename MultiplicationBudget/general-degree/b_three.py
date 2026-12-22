"""A finite cover using both the quadratic and the cubic scale at six products."""

import json
from fractions import Fraction as Q
from math import comb
from pathlib import Path

from flint import arb, ctx

from b_cone import slots, weights
from b_tangent import verify

N = 50
D = Q(68, 5)
CAP = 57
RATIO = Q(21, 250)


def bounds(q, b):
    def upper(j):
        i = j // 2
        if j % 2 == 0:
            return D ** (16 - i) * (
                sum(Q(comb(k, i), 16 ** (k - i)) for k in range(i, 15))
                + Q((15 - i) * comb(16, i), 16 ** (16 - i))
            )
        if i == 12:
            return q
        return (
            N * D ** (14 - i) * sum(Q(comb(k, i), 16 ** (k - i)) for k in range(i, 12))
            + comb(12, i) * (D / 16) ** (12 - i) * q
            + (12 - i) * comb(13, i) * (D / 16) ** (13 - i) * b
            + comb(14, i) * comb(13 - i, 2) * (D / 16) ** (14 - i)
        )

    return [upper(j) for j in slots] + [Q(1), D / 16]


def ball(q):
    return arb(q.numerator) / q.denominator


def run():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ctx.prec = 200
    tau, outer = json.loads(
        Path(__file__).with_name("caps-50.json").read_text(encoding="ascii")
    )
    assert D**3 >= N**2 and slots[0] == 28 and slots[2] == 25
    umax = Q(CAP, 9)
    H = bounds(Q(CAP) ** 2, umax)
    assert all(a <= CAP**w for a, w in zip(H, weights, strict=True))
    assert H[0] <= RATIO * CAP**2
    end = -(CAP**2)
    for lo, hi, r in tau:
        assert lo == end and lo < hi
        end = hi
        ma, mi = Q(r["T"], 10**9), Q(r["Tlo"], 10**9)
        assert 0 < mi < ma
        P = Q(r["q0"], 10**15)
        b = bounds(Q(max(abs(lo), abs(hi))), umax)
        eps = [umax * ma] + [b[i] * ma ** weights[i] for i in [*range(24), 25]]
        eps[3] = max(abs(P - x * y * y) for x in [lo, hi] for y in [mi, ma])
        p = [Q(0)] * 26
        p[3] = P
        t, c = verify(r, 0, list(map(ball, p)), list(map(ball, eps)))
        good = t > -(ball(ma) ** 3) and t < -(ball(mi) ** 3) and c < 1
        print(
            "tau",
            lo,
            hi,
            "ratio",
            c.str(7),
            "interval",
            (t.lower().str(9), t.upper().str(9)),
            good,
            flush=True,
        )
        assert good
    assert end == CAP**2
    seen = set()
    for sig, a0, a1, p0, p1, r in outer:
        assert sig in (-1, 1) and 0 <= a0 < a1 <= 256 and -256 <= p0 < p1 <= 256
        seen.update((sig, i, j) for i in range(a0, a1) for j in range(p0, p1))
        h = Q(r["T"], 10**9)
        p = [Q(a1 + a0, 512 * 9), RATIO * Q(p1 + p0, 512)] + [Q(0)] * 24
        eps = [Q(a1 - a0, 512 * 9), RATIO * Q(p1 - p0, 512)] + [
            H[i] * (h / CAP) ** weights[i] for i in range(26) if i not in (0, 2)
        ]
        t, c = verify(r, sig, list(map(ball, p)), list(map(ball, eps)))
        good = t > 0 and t < ball(h) and c < 1
        print(
            "side",
            sig,
            a0,
            a1,
            p0,
            p1,
            "ratio",
            c.str(7),
            "interval",
            (t.lower().str(9), t.upper().str(9)),
            good,
            flush=True,
        )
        assert good
    assert len(seen) == 2 * 256 * 512
    # The small-gamma change of scale uses (D/N)^3 >= 1/N.
    assert (D / N) ** 3 * N >= 1
    a = Q(CAP, 9 * N)
    b = Q(CAP**2, N**2)
    rows = [3, *range(5, 31)]
    assert sum(32 - j for j in rows if j not in (25, 27, 29)) == 391
    loss = a * b * Q(391, 406) / (2 * N**2)
    assert loss < Q(3171, 10**8)
    print("volume missed at most", loss)
    print("PASS")


if __name__ == "__main__":
    run()
