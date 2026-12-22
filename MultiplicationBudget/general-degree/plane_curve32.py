"""Exact arithmetic for the 65 tilted planes. Run python -B plane_curve32.py."""

import json
from itertools import combinations
from pathlib import Path

import sympy as sp

from vertical_lines32 import a, c, chart, l

DATA = Path(__file__).with_name("plane-vertical32.json")
u, v = sp.symbols("u v")
VARS = (a, u, v)
PAIRS = [(i, j) for i, j in combinations(range(2, 14), 2) if (i, j) != (11, 13)]
SCALE = 10**64
RADIUS = sp.Rational(1, 10**36)


def forms(polys, i, j):
    flags = {c[r]: sp.S.Zero for r in range(2, 14)}
    for h in range(1, 1 + 13 // i):
        for b in range(h + 1):
            k = (h - b) * i + b * j
            if k <= 13:
                flags[c[k]] += (
                    sp.binomial(sp.Rational(1, 4), h)
                    * sp.binomial(h, b)
                    * 4**h
                    * u ** (h - b)
                    * v**b
                )
    flags[l] = sp.S.One
    return [sp.Poly(p.xreplace(flags), *VARS, domain=sp.QQ) for p in polys]


def certify(fs, nums):
    assert len(nums) == 3 and all(type(n) is int for n in nums)
    x = [sp.Rational(n, SCALE) for n in nums]
    assert min(map(abs, x)) > RADIUS
    M = 1 + int(max(map(abs, x)))
    assert max(map(abs, x)) + RADIUS <= M
    val = sp.zeros(3, 1)
    jac = sp.zeros(3, 3)
    H = 0
    for k, f in enumerate(fs):
        h = 0
        for mm, b in f.terms():
            term = b * sp.prod(xi**mi for xi, mi in zip(x, mm))
            val[k] += term
            for t, mt in enumerate(mm):
                jac[k, t] += term * mt / x[t]
            n = sum(mm)
            if n >= 2:
                h += abs(b) * n * (n - 1) * M ** (n - 2)
        H = max(H, h)
    inv = jac.inv()
    shift = max(map(abs, inv * val)) / RADIUS
    bound = RADIUS * H * max(sum(map(abs, inv.row(t))) for t in range(3))
    assert 4 * shift < 1 and 4 * bound < 1
    return shift, bound


def check():
    polys = chart()
    for f, n in zip(polys, (10, 12, 13)):
        P = sp.Poly(f, a, l, *c[2:], domain=sp.QQ)
        assert {
            sum(i * j for i, j in zip(m, (2, 1, *range(2, 14)))) for m in P.monoms()
        } == {n}
    print("Weighted homogeneity verified for F, G, J.")
    rows = json.loads(DATA.read_text(encoding="utf-8-sig"))
    assert [(i, j) for i, j, *_ in rows] == PAIRS and len(PAIRS) == 65
    results = []
    for i, j, *nums in rows:
        fs = forms(polys, i, j)
        results.append(certify(fs, nums))
    print("All 65 pairs have simple roots and all three coordinates are nonzero.")
    for k, lab in enumerate(("relative residual", "derivative bound")):
        t = max(z[k] for z in results)
        print(lab, "<=", sp.ceiling(t * 10**40), "*10^-40")
    fs = forms(polys, 11, 13)
    f, g, w = [sp.Poly(f.as_expr(), a) for f in fs]
    assert all(not u0.as_expr().has(u, v) for u0 in (f, g))
    assert sp.gcd(f, g).monic().as_expr() == a
    assert sp.expand(w.as_expr().subs(a, 0) - (8 * u - 2 * v)) == 0
    print("Exceptional pair (11,13) angular system has rank at most two.")


if __name__ == "__main__":
    check()
