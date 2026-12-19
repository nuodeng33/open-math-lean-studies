"""Exact graph identities for GRAM.md. Run with assertions and python-flint."""

import contextlib
import io
import itertools
import runpy
from pathlib import Path

from flint import fmpq_mat, fmpq_mpoly_ctx

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
root = Path(__file__).resolve().parents[1]
with contextlib.redirect_stdout(io.StringIO()):
    aa = runpy.run_path(str(root / "J44AA" / "verify-joint-polar.py"))
vs = aa["vs"]
X = vs[-1]
slots = aa["tags"]
free = (0, 1, 2, 4)


def coeff(f, j):
    return aa["c"](f, j)


def collect(f, indices):
    return sum(coeff(f, i) * X**i for i in indices)


def source(k):
    v = vs[:-1]
    old, ds = aa["values"](k, v)
    D = ds[0]
    if k == "A":
        A, B, chi, d, f, t6, t5, t3, al, be, o, gam, *_ = v
        q, j, n4, n2, n1, r, s = v[20:]
        g = chi + A * f + B * d - 2 * A * B
        T = X**12 + d * X**10 + f * X**9 + g * X**7 + t6 * X**6 + t5 * X**5 + t3 * X**3
        R = T + o * D
        Z = sum(
            z * X**i for i, z in zip((8, 6, 5, 4, 3, 2, 1, 0), v[12:20], strict=True)
        )
        M = R * (X**4 + al * X**2 + be * X + gam) + Z - gam * o * D
        N = q * R + (j - q * o) * D + n4 * X**4 + n2 * X**2 + n1 * X
        new = M * M - N * N + r * R + (s - r * o) * D
    else:
        A, B, _, chi, *_ = v
        d, f = v[7:9]
        g = chi + A * f + B * d - 2 * A * B
        M = (
            X**12
            + d * X**10
            + f * X**9
            + g * X**7
            + sum(
                z * X**i for i, z in zip((8, 6, 5, 4, 3, 2, 1, 0), v[9:17], strict=True)
            )
        )
        q, u4, u2, u1 = v[17:21]
        N = q * D + u4 * X**4 + u2 * X**2 + u1 * X + (v[21] if k == "B" else 0)
        F = sum(z * X**i for i, z in zip((4, 2, 1, 0), v[22:26], strict=True))
        if k == "B":
            S = D * (M - N) + F
            new = (M + N) * S + v[26] * D
        else:
            S = M * M - N * N + v[21] * D + F
            new = D * S + v[26] * M
        assert collect(S, free) - F == collect(S - F, free)
        assert all(coeff(N, i) == q * coeff(D, i) for i in (6, 5, 3))
    assert new == old
    return new


def graph(k):
    # Independent variables for every lifted slot. Reinsert their exact
    # source polynomials in each lifted equation by term expansion.
    orig = source(k)
    size = {"A": 42, "B": 46, "C": 51}[k]
    ctx = fmpq_mpoly_ctx.get([f"t{i}" for i in range(size)] + ["x"])
    *var, x = ctx.gens()
    subs = []
    eq = []

    def let(z):
        subs.append(z)
        return var[len(subs) - 1]

    def take(poly, inds):
        return sum(let(coeff(poly, i)) * x**i for i in inds)

    def slot(poly, i):
        return ctx.from_dict(
            {e[:-1] + (0,): u for e, u in poly.to_dict().items() if e[-1] == i}
        )

    def match(a, b, indices):
        eq.extend(slot(a - b, j) for j in indices)

    v = vs[:-1]
    _, ds = aa["values"](k, v)
    D = ds[0]
    A, B, chi, d, f = [
        let(v[i]) for i in ((0, 1, 2, 3, 4) if k == "A" else (0, 1, 3, 7, 8))
    ]
    i, j = (3, 4) if k == "A" else (7, 8)
    g0 = v[2 if k == "A" else 3] + v[0] * v[j] + v[1] * v[i] - 2 * v[0] * v[1]
    g = let(g0)
    eq.append(g - chi - A * f - B * d + 2 * A * B)
    dl = x**8 + A * x**6 + B * x**5 + chi * x**3
    top = x**12 + d * x**10 + f * x**9 + g * x**7
    top0 = X**12 + v[i] * X**10 + v[j] * X**9 + g0 * X**7
    if k == "A":
        T = top0 + v[5] * X**6 + v[6] * X**5 + v[7] * X**3
        R = T + v[10] * D
        rl = top + take(R, (8, 6, 5, 3))
        Z = sum(
            z * X**l for l, z in zip((8, 6, 5, 4, 3, 2, 1, 0), v[12:20], strict=True)
        )
        M = R * (X**4 + v[8] * X**2 + v[9] * X) + v[11] * T + Z
        al, be, ga = map(let, (v[8], v[9], v[11]))
        ml = x**16 + take(M, range(15))
        match(ml, rl * (x**4 + al * x**2 + be * x + ga), (14, 13, 12, 11, 10, 9, 7))
        N = v[20] * T + v[21] * D + v[22] * X**4 + v[23] * X**2 + v[24] * X
        q = let(v[20])
        j0 = let(v[21] - v[20] * v[10])
        nl = q * x**12 + take(N, (10, 9, 8, 7, 6, 5, 4, 3, 2, 1))
        match(nl, q * rl + j0 * dl, (10, 9, 8, 7, 6, 5, 3))
        yl = ml * ml - nl * nl + let(v[25]) * rl + let(v[26] - v[25] * v[10]) * dl
    else:
        dl += take(D, free)
        lo = (8, 6, 5, 4, 3, 2, 1, 0)
        M = top0 + sum(z * X**l for l, z in zip(lo, v[9:17], strict=True))
        ml = top + take(M, lo)
        N = (
            v[17] * D
            + v[18] * X**4
            + v[19] * X**2
            + v[20] * X
            + (v[21] if k == "B" else 0)
        )
        q = let(v[17])
        nl = q * x**8 + take(N, range(7))
        match(nl, q * dl, (6, 5, 3) if k == "B" else (6, 5, 3, 0))
        F = sum(z * X**l for l, z in zip((4, 2, 1, 0), v[22:26], strict=True))
        if k == "B":
            S = D * (M - N) + F
            sl = x**20 + take(S, range(19))
            match(sl, dl * (ml - nl), set(range(19)) - set(free))
            yl = (ml + nl) * sl + let(v[26]) * dl
        else:
            S = M * M - N * N + v[21] * D + F
            sl = x**24 + take(S, range(23))
            match(sl, ml * ml - nl * nl + let(v[21]) * dl, set(range(23)) - set(free))
            yl = dl * sl + let(v[26]) * ml
    assert len(subs) == size
    for j in slots:
        eq.append(slot(yl, j))
    assert len(eq) == size

    def subst(poly):
        y = 0
        for e, c in poly.to_dict().items():
            assert e[-1] == 0
            val = c
            for l, b in enumerate(e[:-1]):
                if b:
                    val = val * subs[l] ** b
            y += val
        return y

    assert all(subst(p) == 0 for p in eq[:-27])
    assert all(subst(p) == coeff(orig, j) for p, j in zip(eq[-27:], slots, strict=True))
    ds = [max(map(sum, f.to_dict())) for f in eq]
    assert set(ds) == {1, 2} and ds.count(1) == 4
    print(k, size, ds.count(2), ds.count(2) // 2 + 1)
    return subs, eq


def ranks():
    # x_i^2=1. Degree two on 4 variables is strictly over half.
    # Use 3 variables instead for equality at floor(3/2).
    pts = list(itertools.product((-1, 1), repeat=3))
    for mask in range(1, 256):
        S = [u for i, u in enumerate(pts) if mask >> i & 1]
        mat = [[1, a, b, c, a * b, a * c, b * c] for a, b, c in S]
        h = fmpq_mat([r[:4] for r in mat]).rank()
        assert 2 * h >= len(S) and 2 * fmpq_mat(mat).rank() > len(S)
        if mask == 255:
            assert 2 * h == len(S)
    print("255 subsets, equality and strict step checked")


if __name__ == "__main__":
    for key in "ABC":
        graph(key)
    ranks()
