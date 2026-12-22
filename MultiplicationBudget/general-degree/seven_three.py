"""Exact projected coefficient bounds and signed interval estimates at degree 44."""

import json
from fractions import Fraction as Q
from math import comb
from pathlib import Path

from flint import arb, ctx
from flint import arb_mat as Mat

from adjoint_bounds import C as C0
from adjoint_check import ball, graph_test, jac
from seven_cone import SLOTS, WEIGHTS, equations

N = Q(4, 3)
D = Q(303, 250)
C = Q(41, 20)
B = C / C0
PMAX = Q(517, 1000)


def limit(j):
    i = j // 2
    if j % 2 == 0:
        return D ** (22 - i) * (
            sum(Q(comb(k, i), 22 ** (k - i)) for k in range(i, 21))
            + Q((21 - i) * comb(22, i), 22 ** (22 - i))
        )
    if i == 18:
        return C * C
    return (
        N * D ** (20 - i) * sum(Q(comb(k, i), 22 ** (k - i)) for k in range(i, 18))
        + comb(18, i) * (D / 22) ** (18 - i) * C * C
        + (18 - i) * comb(19, i) * (D / 22) ** (19 - i) * B
        + comb(20, i) * comb(19 - i, 2) * (D / 22) ** (20 - i)
    )


def projected(x, t, sigma, rat=Q):
    s = x[5]
    values = x[:5] + [s * t[0]] + x[6:]
    target = [s * s * t[1], t[2], sigma * s * s] + t[3:]
    return equations(values, target, False, rat)


def verify(entry, H):
    i, j = entry["a"]
    k, l = entry["p"]
    eps = entry["om_sign"]
    sg = entry["q_sign"]
    assert (
        0 <= i < j <= 256 and -256 <= k < l <= 256 and sg in (-1, 1) and eps in (-1, 1)
    )
    a, p = eps * Q(i + j, 512) / C0, Q(k + l, 512) * PMAX
    centers = [ball(a), ball(p)] + [arb(0)] * 36
    smax = Q(entry["max"], 10**9)
    radii = [Q(j - i, 512) / C0, Q(l - k, 512) * PMAX] + [
        r * (smax / C) ** w
        for m, (r, w) in enumerate(zip(H, WEIGHTS, strict=True))
        if m not in (0, 2)
    ]
    radii = list(map(ball, radii))
    assert len(radii) == 38 and all(t > 0 for t in radii)
    x = [arb(n) / 10**16 for n in entry["center"]]
    V = Mat(entry["basis"]) * (arb(1) / 10**13)
    r = [arb(n) / 10**16 for n in entry["radius"]]
    assert (
        len(x) == 37
        and V.nrows() == 37
        and V.ncols() == 36
        and len(r) == 36
        and all(t > 0 for t in r)
    )
    J, F = jac(x, centers, sg, evaluator=projected)
    R = (J * V).inv().mid()
    assert 0 not in R.det()
    L = -(V * R * F).mid()
    rows = [
        [V[i, j] * r[j] for j in range(36)] + [L[i, j] * radii[j] for j in range(38)]
        for i in range(37)
    ]
    rows += [
        [arb(0)] * 36 + [int(i == j) * radii[j] for j in range(38)] for i in range(38)
    ]
    diff = sum(abs(t) for t in rows[5])
    assert x[5] - diff > 0 and x[5] + diff < ball(smax)
    kappa, g, ratios, _ = graph_test(sg, x, centers, rows, r, R, evaluator=projected)
    print(
        sg,
        i,
        j,
        k,
        l,
        "s lower",
        (x[5] - diff).str(7),
        "margin",
        (ball(smax) - x[5] - diff).str(7),
        "kappa",
        kappa.str(7),
        "guard",
        g.str(7),
        "ratio",
        max(t.upper() for t in ratios).str(7),
        flush=True,
    )
    return {(sg, a, b) for a in range(i, j) for b in range(k, l)}


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ctx.prec = 200
    assert D**3 > N**2 and C0 == Q(1123, 100)
    assert SLOTS[0] == 40 and SLOTS[2] == 37
    H = [limit(j) for j in SLOTS] + [Q(1), D / 22]
    assert H[0] <= C**2 * PMAX and all(
        a <= C**w for a, w in zip(H, WEIGHTS, strict=True)
    )
    raw = C * C + 19 * (D / 22) * B + 190 * (D / 22) ** 2
    assert raw**3 < 2**7
    print("central row 37 bound", raw)
    entries = json.loads(
        Path(__file__).with_name("seven-three-seeds.json").read_text(encoding="ascii")
    )
    covered = set()
    for entry in entries:
        covered.update(verify(entry, H))
    assert len(covered) == 2 * 256 * 512
    print("PASS")


if __name__ == "__main__":
    main()
