"""All 114 quartic directions independently verified in integer arithmetic.
Python >= 3.10, python-flint. Pass --directory with the four original JSON files.
"""

import argparse
import json
from concurrent.futures import ProcessPoolExecutor
from itertools import pairwise, product
from pathlib import Path

from flint import arb_mat, ctx
from flint import fmpz as Z
from flint import fmpz_mat as Mat
from flint import fmpz_poly as Poly

W = Z(1) << 156
SCALE = [W**n for n in range(13)]
DIM = 39
KEYS = sorted(
    (u, l)
    for u in range(4)
    for l in range(11)
    if 3 <= 4 * l + u <= 42 and 4 * l + u != 4
)
assert len(KEYS) == DIM
ONE = {(0, 0): 1}
T0 = {(0, 1): 1}
U = {(1, 0): 1}
V = {(2, 0): 1}


def nrm(poly):
    return sum(abs(c) for c in poly.coeffs())


class Ring:
    """Exact polynomial p/W**n, optionally with all signs replaced by plus."""

    __slots__ = ("n", "p")
    absolute = False

    def __init__(self, p, n=1):
        self.p = p if isinstance(p, Poly) else Poly([Z(p)])
        self.n = n

    def scaled(self, n):
        assert n >= self.n
        return self.p if self.n == n else self.p * SCALE[n - self.n]

    def __mul__(self, y):
        if isinstance(y, Ring):
            return Ring(self.p * y.p, self.n + y.n)
        assert type(y) is int
        return Ring(self.p * (abs(y) if self.absolute else y), self.n)

    __rmul__ = __mul__

    def __neg__(self):
        return self if self.absolute else Ring(-self.p, self.n)

    def __add__(self, y):
        if not isinstance(y, Ring):
            if not y:
                return self
            y = Ring(abs(y) if self.absolute else y, 0)
        n = max(self.n, y.n)
        return Ring(self.scaled(n) + y.scaled(n), n)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y


def target(slot, coef):
    return {(slot % 4, slot // 4): coef}


def plus(*pairs):
    a = {}
    for coef, q in pairs:
        for key, c in q.items():
            # When computing the majorant all integer multipliers are positive.
            if Ring.absolute and type(coef) is int:
                coef = abs(coef)
            val = coef * c
            a[key] = a.get(key, 0) + val
    return a


def mul(x, y):
    a = {}
    for (i, r), u in x.items():
        for (j, s), v in y.items():
            if i + j < 4:
                key = i + j, r + s
                a[key] = a.get(key, 0) + u * v
    return a


def slots(Y):
    return [
        Y[key] if isinstance(Y.get(key, 0), Ring) else Ring(Y.get(key, 0), 0)
        for key in KEYS
    ]


def equations(x, w, jac=False, raw=False):
    k, h, j, n, i, v, g, l, a, r, s = x[:11]
    H = {(0, 2): 1, (1, 1): k, (2, 1): n, (3, 0): g}
    T = {
        (0, 3): 1,
        (1, 2): h,
        (1, 1): j,
        (2, 2): i,
        (2, 1): v,
        (3, 1): g + n * h + k * i - 2 * k * n,
        (3, 0): l,
    }
    phi = (T, H, T0, ONE, U, V)

    def block(z):
        u, p, b, y, m1, k1, m2, k2, pt, ph = z[:10]
        L = plus((2, T), (u, H), (b, T0), (m1, U), (m2, V))
        N = plus((1, H), (y, T0), (k1, U), (k2, V))
        disc = u * u - 4 * p
        N2 = mul(N, N)
        # Store four times the single product.
        P = plus(
            (1, mul(L, L)),
            (-disc, N2),
            *[(4 * q, Y) for q, Y in zip(z[8:], phi, strict=True)],
        )
        return P, L, N, N2, disc, u, pt, ph

    left, right = block(x[11:25]), block(x[25:])
    P, Q = left[0], right[0]
    u, t = x[11], x[25]
    d = u - t
    G = plus((1, P), (-1, Q))
    F = plus((a + u, Q), (-(a + t), P))
    rest = plus((r, T), (s, H), (-1, w))
    out = plus((1, mul(F, G)), (16 * d * d, rest))
    if raw:
        return out
    if not jac:
        return slots(out)
    assert not Ring.absolute
    # Differentiate the bilinear form first, with respect to its two product blocks.
    L0 = plus((1, F), (-(a + t), G))
    R0 = plus((a + u, G), (-1, F))
    tder = plus((16 * d * d * r, ONE))
    hder = plus((16 * d * d * s, ONE))
    cols = []
    for data, der, other in [
        (left, L0, plus((1, mul(Q, G)), (32 * d, rest))),
        (right, R0, plus((-1, mul(P, G)), (-32 * d, rest))),
    ]:
        _, L, N, N2, disc, b, pt, ph = data
        e1, e2 = mul(der, L), mul(der, N)
        tder = plus((1, tder), (4, e1), (4 * pt, der))
        hder = plus((1, hder), (2 * b, e1), (-2 * disc, e2), (4 * ph, der))
        pp = mul(der, N2)
        cols.append(plus((2, mul(e1, H)), (-2 * b, pp), (1, other)))
        cols.append(plus((4, pp)))
        for m in (T0, U, V):
            cols.extend([plus((2, mul(e1, m))), plus((-2 * disc, mul(e2, m)))])
        cols.extend([plus((4, mul(der, q))) for q in phi])

    def tr(slot):
        return mul(tder, target(slot, 1))

    def mix(s, h0, w):
        return plus(
            (1, mul(hder, target(s, 1)) if s else {}),
            (1, tr(h0) if h0 else {}),
            (w, tr(7)),
        )

    cols = [
        mix(5, 0, i - 2 * n),
        mix(0, 9, n),
        tr(5),
        mix(6, 0, h - 2 * k),
        mix(0, 10, k),
        tr(6),
        mix(3, 7, 0),
        tr(3),
        plus((-1, mul(G, G))),
        plus((16 * d * d, T)),
        plus((16 * d * d, H)),
    ] + cols
    assert len(cols) == 39
    return slots(out), list(zip(*map(slots, cols), strict=True))


def matrix(vals):
    return Mat(DIM, DIM, list(vals))


def abs_mat(m):
    return matrix(map(abs, m.entries()))


def max_row(m):
    return max(sum(row) for row in m.tolist())


def truncval(p, k):
    return p[k] if k < len(p) else Z(0)


def inverse(J):
    # Propose an integer matrix only. The proof checks the result without arb.
    M = matrix(p.scaled(8)[0] for row in J for p in row)
    T = (arb_mat(M).inv() * SCALE[9]).mid()
    return matrix(v.floor().unique_fmpz() for v in T.entries())


def predictor(x, w, degree):
    w0 = {k: Ring(t.p[0]) for k, t in w.items()}
    for _ in range(3):
        y, J = equations(x, w0, True)
        b = inverse(J)
        z = b * Mat(39, 1, [s.scaled(9)[0] for s in y])
        x = [
            Ring(t.p[0] - dz // SCALE[9]) for t, dz in zip(x, z.entries(), strict=True)
        ]
    _, J = equations(x, w0, True)
    B = inverse(J)
    for k in range(1, degree + 1):
        y = equations(x, w)
        val = B * Mat(39, 1, [s.scaled(9)[k] for s in y])
        for t, v in zip(x, val.entries(), strict=True):
            t.p[k] = (-v) // SCALE[9]
    return x, B


def guard(x, r):
    k, h, _, n, i, _, g = x[:7]
    y = [
        x[11] - x[25],
        x[11] * x[11] - 4 * x[12],
        x[25] * x[25] - 4 * x[26],
        g - n * (h - k) - k * (i - n) + 2 * (h - k) * (i - n),
        k,
    ]

    # Expand every guard in the small error variables, with positive
    # coefficients. The constant part already uses exact signed arithmetic.
    def major(v):
        return Ring(Poly([nrm(v.p), r]))

    Ring.absolute = True
    K, H, N, I, G = map(major, [k, h, n, i, g])
    u, p, t, q = map(major, [x[11], x[12], x[25], x[26]])
    upper = [
        u - t,
        u * u - 4 * p,
        t * t - 4 * q,
        G - N * (H - K) - K * (I - N) + 2 * (H - K) * (I - N),
        K,
    ]
    Ring.absolute = False
    for ix, (val, maj) in enumerate(zip(y, upper, strict=True)):
        center = val.scaled(2)
        gate = (
            abs(center[0])
            - nrm(center.right_shift(1))
            - nrm(maj.scaled(2).right_shift(1))
        )
        assert gate > 0 and (ix not in (1, 2) or center[0] > 0)


def higher(x, w, r):
    Ring.absolute = True
    ww = {k: Ring(nrm(y.p)) for k, y in w.items()}
    xx = [Ring(Poly([nrm(y.p), r])) for y in x]
    f = equations(xx, ww)
    Ring.absolute = False
    b = Z(0)
    for a in f:
        p = a.scaled(9)
        assert all(z >= 0 for z in p.coeffs())
        b = max(b, sum(m * p[m] for m in range(2, len(p))))
    return b


def test(data):
    kind, name, code, seed, wraw = data
    ctx.prec = 220
    x0 = [Ring(W * z // 10**14) for z in seed]
    w = {(s % 4, s // 4): Ring(Poly([a, b])) for s, a, b in wraw}
    degree = 0 if kind == 0 else 19
    x, B = predictor(x0, w, degree)
    guard(x, W >> 42)
    F, J = equations(x, w, True)
    # Residual at the predictor is exact over the common denominator W^9.
    residual = max(nrm(y.scaled(9)) for y in F)
    radius = W >> 42
    # Higher terms estimate uses both the function and its first variation.
    rest = higher(x, w, radius)
    # Enclose J in a lower precision integer grid, absorbing the entrywise
    # conversion error plus all coefficients above order 18 in one row sum.
    items = [p.scaled(8) for row in J for p in row]
    keep = 0 if kind == 0 else 18
    Jc = [matrix(item[t] // SCALE[7] for item in items) for t in range(keep + 1)]
    tail = (
        max_row(matrix(nrm(item.right_shift(keep + 1)) for item in items))
        + (keep + 1) * 39 * SCALE[7]
    )
    Bs = [B]
    for n in range(1, 1 if kind == 0 else 9):
        T = Mat(39, 39)
        for i in range(n):
            T += Bs[i] * Jc[n - i]
        R = -(T * B)
        Bs.append(matrix(v // SCALE[2] for v in R.entries()))
    bnorm = max_row(sum((abs_mat(v) for v in Bs), Mat(39, 39)))
    I = matrix(int(i == j) * SCALE[2] for i in range(39) for j in range(39))
    loss = Mat(39, 39)
    for n in range(keep + len(Bs)):
        C0 = I if n == 0 else Mat(39, 39)
        for r, Bcoef in enumerate(Bs):
            if 0 <= n - r <= keep:
                C0 -= Bcoef * Jc[n - r]
        loss += abs_mat(C0)
    # norm(I - BJ) <= loss/W^2 + (bnorm/W)*(tail/W^8).
    # The radius in real units is radius/W.
    score = (max_row(loss) * SCALE[7] + bnorm * tail) * radius + bnorm * (
        residual + rest
    )
    denom = SCALE[9] * radius
    assert score < denom, (name, code, int(score * 1000 // denom))
    return int((score * 10**9 + denom - 1) // denom)


def read(directory):
    def js(name):
        return json.loads((directory / (name + ".json")).read_text(encoding="ascii"))

    axis = js("quartic-axis44")
    assert {(i, s) for i, s, *x in axis} == set(product(range(9), (-1, 1))) and len(
        axis
    ) == 18
    for i, s, *x in axis:
        yield (0, "axis", (i, s), x, [(39, 4 * W, 0), (4 * i + 3, s * W, 0)])
    signed = js("quartic-b8-44")
    assert {i for i, x in signed} == {-1, 1} and len(signed) == 2
    for s, x in signed:
        yield (0, "b8", s, x, [(39, 4 * W, 0), (34, s * W, 0)])
    for name, last, count in [("quartic-pair44", 31, 37), ("quartic-mixed44", 38, 57)]:
        data = js(name)
        assert len(data) == count
        for k in range(3):
            edge = sorted((l, r) for i, l, r, _ in data if i == k)
            assert edge[0][0] == (-(2**18) if k == 0 else 0) and edge[-1][1] == 2**18
            assert (
                all(a < b for a, b in edge)
                and sum(b - a for a, b in edge) == edge[-1][1] - edge[0][0]
            )
            assert all(b <= c for (a, b), (c, d) in pairwise(edge))
        for mode, l, r, x in data:
            assert mode in (0, 1, 2)
            u = ((l + r) * W // (2**19), (r - l) * W // (2**19))
            q, t = [((W, 0), u), (u, (W, 0)), (u, (-W, 0))][mode]
            yield (1, name, (mode, l, r), x, [(39, 4 * W, 0), (35, *q), (last, *t)])


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ap = argparse.ArgumentParser()
    ap.add_argument("--directory", type=Path, default=Path(__file__).parent)
    ap.add_argument("--jobs", type=int, default=1)
    args = ap.parse_args()
    rows = list(read(args.directory))
    assert len(rows) == 114
    groups = {}
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for row, v in zip(rows, pool.map(test, rows), strict=True):
            groups.setdefault(row[1], []).append(v)
    for name, z in groups.items():
        print(name, len(z), "max contraction score times 1e9 at most", max(z))
    print("PASS")


if __name__ == "__main__":
    main()
