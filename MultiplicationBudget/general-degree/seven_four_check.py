"""Independent reverse and physical checks for the 86 four-row boxes at degree 44.
Pass the JSON Lines file as the only argument. Python >= 3.10 and python-flint.
"""

import json
import sys
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path

from flint import arb as A
from flint import arb_mat as Matrix
from flint import arb_poly as Poly
from flint import ctx

from seven_independent44 import Jet, S, ball, equations, norm, weight

C = Q(191, 100)
N = Q(1, 8)
D = Q(1, 4)
C0 = Q(1123, 100)
B = C / C0
H = [j for j in S if j not in (35, 37)]


def envelope(j):
    i = j // 2
    d = D / 22
    if j % 2 == 0:
        extra = comb(22, i) * (-d) ** (22 - i) + D * comb(21, i) * (-d) ** (21 - i)
        upper = abs(extra) + sum(
            comb(k, i) * d ** (k - i) * D ** (22 - k) for k in range(i, 21)
        )
    else:
        upper = sum(N * D ** (20 - k) * comb(k, i) * d ** (k - i) for k in range(i, 17))
        for k, top in enumerate([C**3, C**2, B, Q(1)], 17):
            term = sum(
                comb(k, l) * d ** (k - l) * comb(l, i) * (-d) ** (l - i)
                for l in range(max(i, 17), k + 1)
            )
            if i <= 16:
                assert term == comb(k, i) * (-d) ** (k - i) * (-1) ** (k - 17) * comb(
                    k - i - 1, k - 17
                )
            else:
                assert term == int(k == i)
            upper += abs(term) * top
    assert 0 < upper <= C ** weight(j)
    return upper


def central():
    assert D**3 == N**2 and D**3 < 4 and N < 2
    d = D / 22
    assert d < C**4 and 1 < C**3
    q37 = C * C + 19 * d * B + 190 * d * d
    q35 = C**3 + 18 * d * C * C + 171 * d * d * B + 1140 * d**3
    assert q37**3 < 2**7 and q35 < 2**3
    assert len(H) == 34
    for j in S:
        envelope(j)
    print("central bounds at 37,35", q37, q35, flush=True)


def partition(rows):
    assert len(rows) == 86
    assert {i for i, *_ in rows} == {0, 1, 2}
    for i in range(3):
        intervals = [r[1:5] for r in rows if r[0] == i]
        beg = -1024 if i == 2 else 0
        area = 0
        for a, b, l, r in intervals:
            assert all(type(z) is int for z in (a, b, l, r))
            assert beg <= a < b <= 1024 and -1024 <= l < r <= 1024
            area += (b - a) * (r - l)
        for (a, b, l, r), (aa, bb, ll, rr) in combinations(intervals, 2):
            assert b <= aa or bb <= a or r <= ll or rr <= l
        assert area == 2048 * (1024 - beg)


def insert(x, p, kind):
    t = x[5]
    m, u = p[:2]
    a, b = ((1, u), (-1, u), (u, 1))[kind]
    it = iter(p[2:-2])
    vals = [a * t * t if j == 37 else b * t * t * t if j == 35 else next(it) for j in S]
    assert next(it, None) is None
    return x[:5] + [m * t] + x[6:], vals + p[-2:]


def evaluate(x, p, kind):
    xx, targ = insert(x, p, kind)
    return equations(xx, targ, 0)


def verify(row):
    kind, ma, mb, lu, ru, rec = row
    h = Q(rec["max"], 10**12)
    assert h > 0
    p = [Q(ma + mb, 2048) / C0, Q(lu + ru, 2048)] + [Q(0)] * 36
    e = [Q(mb - ma, 2048) / C0, Q(ru - lu, 2048)]
    e += [envelope(j) * (h / C) ** weight(j) for j in H] + [
        (h / C) ** 3,
        D * (h / C) ** 4 / 22,
    ]
    p, e = list(map(ball, p)), list(map(ball, e))
    v = [A(z) / 10**17 for z in rec["center"]]
    r = [A(z) / 10**17 for z in rec["radius"]]
    V = Matrix(rec["basis"]) * (A(1) / 10**13)
    assert len(v) == 37 and len(r) == 36 and len(p) == len(e) == 38
    assert all(z > 0 for z in r + e)
    assert V.nrows() == 37 and V.ncols() == 36
    cols = []
    for k in range(75):
        arg = [Poly([t, int(i == k)]) for i, t in enumerate(v + p)]
        col, _ = evaluate(arg[:37], arg[37:], kind)
        cols.append([z[1] for z in col])
    inv = (Matrix(cols[:37]).transpose() * V).inv().mid()
    assert 0 not in inv.det()
    L = -(V * inv * Matrix(cols[37:]).transpose()).mid()
    Jet.tape = []
    x = [
        Jet(
            v[i],
            Matrix(
                [
                    [L[i, j] * e[j] for j in range(38)]
                    + [V[i, j] * r[j] for j in range(36)]
                ]
            ),
        )
        for i in range(37)
    ]
    params = []
    for i in range(38):
        vec = Matrix(1, 74)
        vec[0, i] = e[i]
        params.append(Jet(p[i], vec))
    kappa = v[21] - norm(x[21].r)
    lo = abs(v[5]) - norm(x[5].r)
    hi = abs(v[5]) + norm(x[5].r)
    assert kappa > 0 and lo > 0 and hi < ball(h), (kappa, lo, hi, h)
    f, g = evaluate(x, params, kind)
    guard = abs(g.v) - sum(g.size())
    assert guard > 0
    ratios = []
    for i in range(36):
        vec = Matrix(1, 74)
        vec[0, 38 + i] = r[i]
        y = Jet(A(0), vec)
        for j in range(36):
            y -= f[j] * inv[i, j]
        ratios.append(((abs(y.v) + sum(y.size())) / r[i]).upper())
    assert max(ratios) < 1, max(ratios)
    return max(ratios), lo.lower(), guard.lower(), kappa.lower(), int(v[5] > 0)


def load(path):
    return [
        json.loads(line)
        for line in Path(path).read_text(encoding="ascii").splitlines()
        if line.strip()
    ]


def run(path):
    ctx.prec = 212
    rows = load(path)
    central()
    partition(rows)
    print("closed rectangles checked", flush=True)
    for c in range(3):
        data = []
        for i, row in enumerate(rows):
            if row[0] != c:
                continue
            try:
                data.append(verify(row))
            except Exception:
                print("failed row", i, row[:5], flush=True)
                raise
        ratio, t, g, v, n = zip(*data, strict=True)
        print(
            "face",
            c,
            len(data),
            "positive t",
            sum(n),
            "max ratio",
            max(ratio).str(12),
            "min t abs",
            min(t).str(10),
            "min guard",
            min(g).str(10),
            "min kappa",
            min(v).str(10),
            flush=True,
        )
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    run(sys.argv[1])
