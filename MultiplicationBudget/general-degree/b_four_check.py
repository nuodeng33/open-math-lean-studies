"""Second implementation for the 4-row certificate in degree 32.
Uses the separate even and odd equations and reverse tape of b_three_check.
Pass the seed path as only argument. Python 3.10+ with python-flint.
"""

import json
import sys
from fractions import Fraction as Q
from itertools import combinations
from math import comb

from flint import arb, arb_poly, ctx
from flint import arb_mat as Mat

from b_three_check import Reverse, ball, equations, norm, slots, weights

N, D, C, U = 12, Q(21, 4), 48, 6
G = 2**24


def envelopes():
    """Translate each raw monomial, summing with its high corrections before taking absolute values."""
    d = D / 16
    values = []
    for j, w in zip(slots, weights, strict=True):
        i = j // 2
        if not j % 2:
            a = abs(comb(16, i) * (-d) ** (16 - i) + D * comb(15, i) * (-d) ** (15 - i))
            a += sum(comb(k, i) * d ** (k - i) * D ** (16 - k) for k in range(i, 15))
        else:
            # Each normalized high Q_h contributes binom(h,k) c^(h-k)
            # to Y_(2k+1)/gamma at k=11,...,h.
            a = 0
            for h, limit in enumerate((C**3, C**2, U, 1), 11):
                val = sum(
                    comb(h, k) * d ** (h - k) * comb(k, i) * (-d) ** (k - i)
                    for k in range(max(i, 11), h + 1)
                )
                if i < 11:
                    assert val == (-1) ** (h - 11) * comb(h, i) * comb(
                        h - i - 1, h - 11
                    ) * (-d) ** (h - i)
                else:
                    assert val == int(h == i)
                a += limit * abs(val)
            a += sum(
                comb(k, i) * d ** (k - i) * N * D ** (14 - k) for k in range(i, 11)
            )
        assert 0 < a <= C**w
        values.append(a)
    assert 1 <= C**3 and d <= C**4
    return values


def evaluate(z, sign):
    t, u, m = z[11:14]
    a = [1, -1, u, u][sign]
    b = [u, u, 1, -1][sign]
    yi = iter(z[14:-2])
    ys = [
        a * t * t if j == 25 else b * t * t * t if j == 23 else next(yi) for j in slots
    ]
    assert next(yi, None) is None
    return equations(z[:11] + [m * t], ys + z[-2:], False, arb(1) / 2, arb(1) / 3)


def verify(rec, sign, cent, rad):
    center = [arb(x) / 10**18 for x in rec["x"]] + list(map(ball, cent))
    r = [arb(x) / 10**19 for x in rec["w"]]
    eps = list(map(ball, rad))
    assert (
        len(r) == 12
        and len(eps) == 26
        and len(center) == 38
        and all(t > 0 for t in r + eps)
    )
    S = (
        Mat(12, 12, rec["W"]) * (arb(1) / 10**14)
        if rec["W"]
        else Mat([[int(j == k) for k in range(12)] for j in range(12)])
    )
    assert 0 not in S.det()
    J = []
    for k in range(38):
        vals = [arb_poly([v, int(i == k)]) for i, v in enumerate(center)]
        J.append([v[1] for v in evaluate(vals, sign)])
    B = (Mat(J[:12]).transpose() * S).inv().mid()
    assert 0 not in B.det()
    L = -(S * B * Mat(J[12:]).transpose()).mid()
    Reverse.tape = []
    # Order the 26 external directions first and 12 residuals last.
    a = [
        Reverse(
            center[i],
            Mat(
                [
                    [L[i, j] * eps[j] for j in range(26)]
                    + [S[i, j] * r[j] for j in range(12)]
                ]
            ),
        )
        for i in range(12)
    ]
    for i in range(26):
        v = Mat(1, 38)
        v[0, i] = eps[i]
        a.append(Reverse(center[i + 12], v))
    Y = evaluate(a, sign)
    maxratio = 0
    for i in range(12):
        v = Mat(1, 38)
        v[0, 26 + i] = r[i]
        w = Reverse(arb(0), v)
        for j in range(12):
            w -= Y[j] * B[i, j]
        q = (abs(w.c) + norm(w.a) + norm(w.h) / 2 + w.error()) / r[i]
        assert q < 1, q
        maxratio = max(maxratio, q.upper())
    low = center[11] - norm(a[11].a)
    high = center[11] + norm(a[11].a)
    scale = arb(rec["H"]) / 10**12
    assert -scale < low and high < scale
    assert low > 0 or high < 0
    return maxratio, int(low > 0), min(abs(low).lower(), abs(high).lower())


def partition(group):
    total = 0
    for u, du, m, dm in group:
        assert -G <= u - du < u + du <= G
        assert 0 <= m - dm < m + dm <= G // 8
        total += 4 * du * dm
    # Disjoint interiors and full area imply coverage for closed boxes.
    for (v, dv, n, dn), (u, du, m, dm) in combinations(group, 2):
        assert abs(v - u) >= dv + du or abs(n - m) >= dm + dn
    assert total == 2 * G * (G // 8)


def run(path):
    ctx.prec = 206
    with open(path, encoding="ascii") as f:
        rows = json.load(f)
    assert len(rows) == 758 and all(row[0] in range(4) for row in rows)
    for k in range(4):
        partition([row[1:5] for row in rows if row[0] == k])
    H = envelopes()
    assert D**3 >= N**2 and 8 * U == C and C <= 9 * U
    assert D**3 <= 50**2 and N <= 50
    d = D / 16
    top = sum(
        comb(h, 11) * d ** (h - 11) * b for h, b in enumerate([C**3, C**2, U, 1], 11)
    )
    assert top <= 50**3
    print("Partition, shift coefficients and central bound", top, "PASS", flush=True)
    for face in range(4):
        out = []
        for i, (k, u, du, m, dm, rec) in enumerate(rows):
            if face != k:
                continue
            t = Q(rec["H"], 10**12) / C
            assert t > 0
            cent = [Q(u, G), Q(m, G)] + [Q(0)] * 24
            rad = [Q(du, G), Q(dm, G)]
            rad += [
                h * t**w
                for j, h, w in zip(slots, H, weights, strict=True)
                if j not in (23, 25)
            ]
            rad += [t**3, d * t**4]
            try:
                out.append(verify(rec, face, cent, rad))
            except Exception:
                print("failed record", i, flush=True)
                raise
        print(
            "face",
            face,
            "count",
            len(out),
            "positive t",
            sum(s for _, s, _ in out),
            "max ratio",
            max(v for v, _, _ in out).str(12),
            "min abs(t)",
            min(v for _, _, v in out).str(10),
            flush=True,
        )
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    run(sys.argv[1])
