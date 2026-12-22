"""Independent interval proof using explicit real products and coefficient packing."""

from fractions import Fraction
from math import factorial
from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx

from odd_six_arb import X, guards, identity, limit, n, polynomial, slots

if not __debug__:
    raise RuntimeError("assertions required")
ctx.prec = 352


def check(line, angular, sign=None):
    tag, *r = line.split()
    j, sg, b, *seed = map(int, r)
    assert (
        sg in (-1, 1)
        and int(angular) == j % 2
        and tag in ("A", "B", "C")
        and len(seed) == n
    )
    ib = slots.index(29)
    f = 23 if tag == "A" else 19
    target = [arb(0)] * n
    if angular:
        assert b == 1
        target[slots.index(32 - j)] = arb(1)
    else:
        # Recurrence from differentiating each previous term
        # instead of the closed factorial formula.
        v = Fraction(sg * b * factorial(32 - j), factorial(32))
        a = Fraction(1)
        for step in range(1, 32 // j + 1):
            h = 32 - step * j
            a = a * v * factorial(h + j) / (step * factorial(h))
            if h in slots:
                target[slots.index(h)] = arb(a.numerator) / a.denominator

    def rows(z, left):
        if angular:
            return limit(tag, z, left, 0)
        p = polynomial(tag, z)
        return [p[k + left] for k in slots]

    def eval_at(z):
        pack = [arb_poly([u]) for u in z]
        y = rows(pack, 0)
        cols = []
        for i in range(n):
            zz = pack.copy()
            zz[i] += X**40
            cols.append(rows(zz, 40))
        J = arb_mat(cols).transpose()
        M = arb_mat(J.tolist())
        y = [a - b0 for a, b0 in zip(y, target, strict=True)]
        a = y[ib]
        if angular:
            y[ib] = z[f] - sg
            for i in range(n):
                M[ib, i] = int(i == f)
        return arb_mat([[p] for p in y]), M, J, a

    z = [arb(w) / 10**16 for w in seed]
    for _ in range(7):
        val, M, _, _ = eval_at(z)
        z = [(w - d).mid() for w, d in zip(z, M.solve(val).entries(), strict=True)]
    val, M, J, _ = eval_at(z)
    P, Q = M.inv().mid(), J.inv().mid()
    radius = arb(2) ** -107
    b0 = [u + arb(0, radius) for u in z]
    _, M, J, a = eval_at(b0)
    assert all(abs(t) < radius / 4 for t in (P * val).entries())
    for d in (identity - P * M, identity - Q * J):
        assert all(sum(abs(v) for v in row) < arb(1) / 4 for row in d.tolist())
    assert all(abs(x) > arb(2) ** -18 for x in guards(tag, b0))
    if angular:
        assert abs(a) > arb(2) ** -12
        if sign is not None:
            assert sign in (-1, 1) and sign * a > 0
    print(tag, j, "beta", a.str(12) if angular else "flow sign " + str(sg), "verified")
    return j if angular else (j, sg)


if __name__ == "__main__":
    for angular, name in [(True, "orbit"), (False, "appell")]:
        rows1 = (
            Path(__file__)
            .with_name(name + "-32-seeds.txt")
            .read_text(encoding="ascii")
            .splitlines()
        )
        expected = (
            list(range(9, 30, 2))
            if angular
            else [(i, s) for i in range(2, 14, 2) for s in (-1, 1)]
        )
        assert [check(z, angular) for z in rows1] == expected
    print("PASS: all 23 centers and full differentials checked independently.")
