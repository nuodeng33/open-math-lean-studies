"""Real first-variation arcs at degree 32, over polynomial balls in one parameter."""

from fractions import Fraction
from functools import lru_cache
from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx

if not __debug__:
    raise RuntimeError("assertions required")
ctx.prec = 240
size = 27
slots = [3, *range(5, 31)]


@lru_cache(None)
def compile_map(tag):
    # All polynomials below are sparse coefficient dictionaries.
    # Omit odd times odd to get the first variation.
    ops = []

    def op(kind, a, b):
        if kind == 0 and (a == zero or b == zero):
            return b if a == zero else a
        if kind == 1:
            if a == one or b == one:
                return b if a == one else a
            if a == zero or b == zero:
                return zero
        ops.append((kind, a, b))
        return size + 2 + len(ops)

    one, zero, neg = size, size + 1, size + 2

    def add(a, b):
        return op(0, a, b)

    def mul(a, b):
        return op(1, a, b)

    def sub(a, b):
        return add(a, mul(neg, b))

    def summ(*args):
        w = {}
        for g in args:
            for i, a in g.items():
                w[i] = add(w.get(i, zero), a)
        return w

    def times(g, h):
        w = {}
        for i, a in g.items():
            for j, b in h.items():
                if not i & j & 1:
                    w[i + j] = add(w.get(i + j, zero), mul(a, b))
        return w

    def scl(k, g):
        return {j: mul(k, v) for j, v in g.items()}

    def lin(i, p):
        return {j: i + k for k, j in enumerate(p)}

    if tag == "A":
        H = {8: one, 6: 0, 5: 1, 3: 2}
        T = {12: one, 10: 3, 9: 4, 6: 5, 5: 6, 3: 7}
    else:
        H = {8: one, **lin(0, [6, 5, 4, 3, 2, 1, 0])}
        T = {12: one, **lin(7, [10, 9, 8, 6, 5, 4, 3, 2, 1, 0])}
    T[7] = add(H[3], add(mul(H[6], sub(T[9], H[5])), mul(H[5], sub(T[10], H[6]))))
    if tag == "A":
        M = summ(
            times(summ(T, scl(10, H)), {4: one, 2: 8, 1: 9}),
            scl(11, T),
            lin(12, [8, 6, 5, 4, 3, 2, 1, 0]),
        )
        N = summ(scl(20, T), scl(21, H), lin(22, [4, 2, 1]))
        Y = summ(times(summ(M, N), summ(M, scl(neg, N))), scl(25, T), scl(26, H))
    else:
        U = summ(scl(17, H), lin(18, [4, 2, 1]))
        V = lin(22, [4, 2, 1, 0])
        if tag == "B":
            U = summ(U, {0: 21})
            Y = summ(
                times(summ(times(H, summ(T, scl(neg, U))), V), summ(T, U)), scl(26, H)
            )
        else:
            assert tag == "C"
            Y = summ(
                times(H, summ(times(summ(T, U), summ(T, scl(neg, U))), scl(21, H), V)),
                scl(26, T),
            )
    assert Y[32] == one and 31 not in Y
    return ops, [Y[i] for i in slots]


def eval_chart(tag, x, jac=True):
    ops, rows = compile_map(tag)
    v = list(x) + [1, 0, -1]
    if jac:
        grads = [{i: 1} for i in range(size)] + [{}, {}, {}]
    for k, a, b in ops:
        u, w = v[a], v[b]
        v.append(u * w if k else u + w)
        if jac:
            d = {i: z * w for i, z in grads[a].items()} if k else grads[a].copy()
            for i, z in grads[b].items():
                d[i] = d.get(i, 0) + (z * u if k else z)
            grads.append(d)
    f = [v[i] for i in rows]
    if not jac:
        return f
    return f, [[grads[i].get(j, 0) for j in range(size)] for i in rows]


@lru_cache(None)
def nodes(m):
    ts = [(arb(2 * i + 1) / (2 * m)).cos_pi() for i in range(m)]
    z = arb_poly([0, 1])
    L = [arb_poly([1]), z]
    for _ in range(2, m):
        L.append(2 * z * L[-1] - L[-2])
    B = [
        (
            1
            + 2
            * sum(
                (L[k] * (arb((2 * i + 1) * k) / (2 * m)).cos_pi() for k in range(1, m)),
                arb_poly([]),
            )
        )
        * (arb(1) / m)
        for i in range(m)
    ]
    return [a.mid() for a in ts], B


def mag(poly):
    return sum((abs(a).upper() for a in poly.coeffs()), arb(0)).upper()


def enclose(v):
    return v[0] + arb(0, mag(v - v[0]))


class Problem:
    def __init__(self, ell, tag, kfix, q):
        self.ell = ell
        self.tag = tag
        self.i = slots.index(29)
        self.j = slots.index(32 - (ell + 2))
        self.k = slots.index(32 - 3 * ell)
        self.pos = kfix
        self.q = q

    def system(self, x, beta, jac=True):
        z = eval_chart(self.tag, x, jac)
        if jac:
            F, J = z
        else:
            F = z
        D = F[self.j]
        F[self.j] = x[self.pos] - self.q
        F[self.i] = F[self.i] - beta
        F[self.k] = F[self.k] - 1
        if jac:
            J[self.j] = [0] * size
            J[self.j][self.pos] = 1
            return F, J, D
        return F, D

    def approx(self, x, beta):
        for _ in range(12):
            f, H, _ = self.system(x, beta)
            C = arb_mat(H).inv()
            step = (C * arb_mat([[u] for u in f])).entries()
            if all(abs(v) < arb(2) ** -115 for v in step):
                return [*x, *C.entries()]
            x = [(u - v).mid() for u, v in zip(x, step, strict=True)]
        raise ArithmeticError("predictor")

    def box(self, x0, x1, b0, b1, m=18, rad=-33):
        ts, B = nodes(m)

        def val(t):
            d = (t + 1) / 2
            x = [(u * (1 - d) + v * d).mid() for u, v in zip(x0, x1, strict=True)]
            return self.approx(x, b0 * (1 - d) + b1 * d)

        data = [val(t) for t in ts]

        def blend(y):
            return arb_poly(
                [
                    u.mid()
                    for u in sum(
                        (v * p for v, p in zip(y, B, strict=True)), arb_poly([])
                    ).coeffs()
                ]
            )

        row = [blend(r) for r in zip(*data, strict=True)]
        x = row[:size]
        P = [row[i : i + size] for i in range(size, len(row), size)]
        beta = arb_poly([(b1 + b0) / 2, (b1 - b0) / 2])
        f, _ = self.system(x, beta, False)
        radius = arb(2) ** rad
        err = max(
            mag(sum((a * c for a, c in zip(r, f, strict=True)), arb_poly([])))
            for r in P
        )
        aug = [u + arb(0, radius) for u in x]
        _, J, D = self.system(aug, beta)
        loss = arb(0)
        for i, r in enumerate(P):
            loss = max(
                loss,
                sum(
                    mag(
                        sum((a * c for a, c in zip(r, col, strict=True)), arb_poly([]))
                        - int(i == j)
                    )
                    for j, col in enumerate(zip(*J, strict=True))
                ).upper(),
            )
        ends = (
            max(abs(q(-1) - z).upper() for q, z in zip(x, x0, strict=True)),
            max(abs(q(1) - z).upper() for q, z in zip(x, x1, strict=True)),
        )
        return err / radius, loss, max(ends) / radius, enclose(D), D(-1), D(1)


def run(line, m=21, level=-36, verbose=False):
    ell, tag, *data = line.split()
    pos, fix, bnum, sign, *r = map(int, data)
    ell = int(ell)
    assert (
        tag in "ABC"
        and ell in (3, 5, 7, 9)
        and bnum
        and abs(sign) == 1
        and len(r) == size
    )
    g = Problem(ell, tag, pos, arb(fix) / 10**14)
    beta = arb(bnum) / 10**14
    x = [arb(h) / 10**14 for h in r]
    x = g.approx(x, beta)[:size]
    segments = 0

    def walk(sol, rawb0, rawb1, depth):
        nonlocal segments
        b0, b1 = [beta * (arb(v.numerator) / v.denominator) for v in (rawb0, rawb1)]
        try:
            sol2 = g.approx(sol, b1)[:size]
            v = g.box(sol, sol2, b0, b1, m, level)
            ok = all(t < arb(1) / 4 for t in v[:3])
            if verbose:
                print(
                    " ",
                    ell,
                    depth,
                    float(rawb0),
                    float(rawb1),
                    *(q.str(3) for q in v[:3]),
                    ok,
                    flush=True,
                )
        except (ArithmeticError, ValueError, ZeroDivisionError):
            ok = False
        if not ok:
            if depth > 9:
                raise ValueError("step size")
            mid = (rawb0 + rawb1) / 2
            return walk(walk(sol, rawb0, mid, depth + 1), mid, rawb1, depth + 1)
        if not segments:
            assert v[-2] * sign < 0
        if not rawb1:
            assert v[-1] * sign > 0
        segments += 1
        return sol2

    walk(x, Fraction(1), Fraction(0), 0)
    print(
        "verified",
        ell,
        tag,
        pos,
        (1 if bnum > 0 else -1, sign),
        "segments",
        segments,
        flush=True,
    )
    return ell, 1 if bnum > 0 else -1, sign


if __name__ == "__main__":
    data = (
        Path(__file__)
        .with_name("paired-odd-seeds.txt")
        .read_text(encoding="ascii")
        .splitlines()
    )
    expect = sorted(
        [(e, i, j) for e in (5, 9) for i in (-1, 1) for j in (-1, 1)]
        + [(3, 1, 1), (3, -1, -1), (7, 1, 1), (7, 1, -1)]
    )
    assert sorted(run(line, m=18, level=-32) for line in data) == expect
    print("PASS: all twelve arcs, independent polynomial-ball bounds.")
