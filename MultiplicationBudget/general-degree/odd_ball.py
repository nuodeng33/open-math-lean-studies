"""Independent odd-direction verifier. Arb arithmetic, projected outputs, forward tangents."""

import argparse
import itertools
import json
import math
from pathlib import Path

from flint import arb as R
from flint import arb_mat as Matrix
from flint import arb_poly as Poly
from flint import arb_series as Series
from flint import ctx

ctx.threads = 1
ctx.prec = 188
HALF = R(1) / 2
THIRD = R(1) / 3
QUARTER = R(1) / 4
STEP = 1 << 16
UNIT = 1 << 36
RAD = R(1) / (1 << 24)


def mag(p):
    return sum((z.abs_upper() for z in p.coeffs()), R(0)).upper()


def upmax(seq):
    return max((r.upper() for r in seq), default=R(0))


class Tangent:
    __slots__ = ("g", "v")

    def __init__(self, x, d):
        self.v = x
        self.g = d

    def __add__(self, y):
        if isinstance(y, Tangent):
            g = self.g.copy()
            for i, b in y.g.items():
                g[i] = g[i] + b if i in g else b
            return Tangent(self.v + y.v, g)
        return Tangent(self.v + y, self.g)

    __radd__ = __add__

    def __neg__(self):
        return Tangent(-self.v, {j: -v for j, v in self.g.items()})

    def __mul__(self, y):
        if isinstance(y, Tangent):
            g = {j: v * y.v for j, v in self.g.items()}
            for j, v in y.g.items():
                g[j] = g.get(j, 0) + self.v * v
            return Tangent(self.v * y.v, g)
        return Tangent(self.v * y, {j: v * y for j, v in self.g.items()})

    __rmul__ = __mul__


def times(x, y):
    return y * x if isinstance(y, Tangent) else x * y


def inc(x, y):
    return y + x if isinstance(y, Tangent) else x + y


def output(n, x, abc, d, bound=False):
    # Every integer slot stands for an ordinary even/odd monomial.
    # For a product use U^2=0.  In bound mode all signs are positive.
    a, xi, q = abc
    sg = 1 if bound else -1

    def by(f, v):
        return {i: times(c, v) for i, c in f.items()}

    def add(*polys):
        f = {}
        for g in polys:
            for i, b in g.items():
                f[i] = inc(f.get(i, 0), b)
        return f

    def prod(f, g):
        ret = {}
        for i, p in f.items():
            for j, z in g.items():
                if (i & 1) and (j & 1):
                    continue
                ret[i + j] = inc(ret.get(i + j, 0), times(p, z))
        return ret

    def diff(f, g):
        return add(f, by(g, sg))

    def lin(k, basis):
        return add(*(by(v, x[k + j]) for j, v in enumerate(basis)))

    h = x[0]
    v = x[4]
    if n == 44:
        p = h * (sg * 4) * THIRD
        b = inc(a, v * (sg * 4)) * THIRD
        w = times(h, inc(v, b * sg)) + xi * QUARTER
    else:
        p = h * (sg * 3) * HALF
        b = inc(a, v * (sg * 3)) * HALF
        w = times(h, inc(v, b * sg)) + xi * THIRD
    H = {8: 1, 6: h, 5: v, 3: w}
    T = {
        12: 1,
        10: h + p,
        9: v + b,
        7: w + times(h, b) + times(v, p),
        6: x[1],
        5: x[2],
        3: x[3],
    }
    guard = w + times(h, b) * sg + times(v, p) * sg + times(p, b) * 2
    E = [{i: 1} for i in (4, 2, 1, 0)]
    if n == 44:
        D = [H, *E[:3]]
        V = [T, *D, E[3]]
        M = add(T, lin(6, D))
        N = lin(13, D)
        L = add(H, lin(10, E[:3]))
        K = lin(17, D)
        # Use sum and difference factors rather than the squares in the 36-row model.
        Xp, Xm, Yp, Ym = add(M, N), diff(M, N), add(L, K), diff(L, K)
        mix = by(add(prod(Xp, Ym), prod(Xm, Yp)), HALF)
        blk = add(prod(Xp, Xm), by(prod(Yp, Ym), x[21]), by(mix, x[22]), lin(23, V))
        raw = prod(blk, add(mix, lin(29, V)))
        y = diff(diff(raw, by(T, raw[12])), by(H, raw[8]))
        excluded = (4, 8, 12, 39)
        guards = [x[21], guard]
    else:
        M = add(T, lin(6, [H, *E]))
        N = lin(15, [H, *E])
        D = add(H, lin(11, E))
        raw = prod(add(prod(D, diff(M, N)), lin(20, E)), add(M, N))
        y = diff(raw, by(D, raw[8]))
        excluded = (4, 8, 27)
        guards = [v, x[15], guard]
    out = [
        y[j] if j != n - 3 - 2 * d else inc(y[j], q * sg)
        for j in range(3, n - 3)
        if j not in excluded
    ]
    assert len(out) == len(x)
    return out, guards


def read(row, n, scale):
    d, mode, uz, lo, hi, seeds = row
    assert n in (32, 44) and 2 <= d <= n // 2 - 3 and len(seeds) == n - 8
    z = R(uz) / UNIT
    v0 = R(lo + hi) / (2 * STEP)
    v1 = R(hi - lo) / (2 * STEP)
    if mode == 0:
        assert uz > 0
        p = (scale * z) ** d
        return ([R(1), z, p * v0], [R(0), R(0), p * v1])
    if abs(mode) == 1:
        return ([R(1), z * v0, mode * (scale * z) ** d], [R(0), z * v1, R(0)])
    assert mode * uz > 0 and abs(mode) == 2 and lo == hi == 0
    return ([R(0), R(1), z], [R(0)] * 3)


def jac(n, xx, target, d, kind):
    one = kind(1)
    inp = {i: Tangent(v, {j: one}) for j, (i, v) in enumerate(xx.items())}
    y, guards = output(n, inp, target, d)
    return (
        [p.v for p in y],
        [v.g.get(i, kind(0)) for v in y for i in range(len(xx))],
        [p.v for p in guards],
    )


def predictor(n, row, target, order):
    d = row[0]
    size = 34 if n == 44 else 23
    x = {i + (i >= 5): R(z) / 10**15 for i, z in enumerate(row[-1][:size])}
    for _ in range(3):
        f, J, _ = jac(n, x, target[0], d, R)
        B = Matrix(size, size, J).inv().mid()
        y = B * Matrix(size, 1, f)
        x = {k: (v - c).mid() for (k, v), c in zip(x.items(), y.entries(), strict=True)}
    _, J, _ = jac(n, x, target[0], d, R)
    B = Matrix(size, size, J).inv().mid()
    coeff = {k: [v] for k, v in x.items()}
    for j in range(1, order + 1):
        ctx.cap = j + 1
        inp = {i: Series(v) for i, v in coeff.items()}
        key = [Series([a, b]) for a, b in zip(*target)]
        out, _ = output(n, inp, key, d)
        shift = B * Matrix(size, 1, [f[j] for f in out])
        for v, s in zip(coeff.values(), shift.entries(), strict=True):
            v.append(-s.mid())
    return {i: Poly(v) for i, v in coeff.items()}


def hessian(n, xx, key, d):
    ctx.cap = 3
    inp = {i: Series([mag(v) + RAD, R(1)]) for i, v in xx.items()}
    ext = [Series([mag(q)]) for q in key]
    z, g = output(n, inp, ext, d, bound=True)
    return upmax(a[2] * 2 for a in z), [v[1].upper() for v in g]


def perturbation_majorant(n, x, key, mode, uz, d, scale):
    # At |tau|=|rho|=1/2, splitting the product of two odd slots
    # does not increase the absolute coefficient sum.  A spare unit
    # on every variable also pays for a full first derivative.
    r = {i: mag(u) + RAD + 1 for i, u in x.items()}
    h, v = r[0], r[4]
    a, xi = map(mag, key[:2])
    deg = 3 if n == 44 else 2
    p = h * (deg + 1) / deg
    e = (a + (deg + 1) * v) / deg
    w = h * (v + e) + xi / (deg + 1)
    H = 1 + h + v + w
    T = 1 + h + p + v + e + w + h * e + v * p + r[1] + r[2] + r[3]

    def total(pos, weights):
        return sum((r[pos + i] * w for i, w in enumerate(weights)), R(0))

    if n == 44:
        D = [H, 1, 1, 1]
        W = [T, *D, 1]
        M = T + total(6, D)
        N = total(13, D)
        L = H + total(10, D[1:])
        K = total(17, D)
        cross = M * L + N * K
        core = (
            M * M + N * N + r[21] * (L * L + K * K) + r[22] * cross + total(23, W)
        ) * (cross + total(29, W))
        C = (core + 1) * (1 + T + H)
    else:
        D = [H, 1, 1, 1, 1]
        both = T + total(6, D) + total(15, D)
        L = H + total(11, D[1:])
        core = (L * both + total(20, D[1:])) * both
        C = (core + 1) * (1 + L)
    z = R(abs(uz)) / UNIT
    if mode == 0:
        assert scale * z <= 1
        loss = R(1)
    elif abs(mode) == 1:
        loss = upmax([R(1), (scale * z) ** (n // 2 - 3)])
    else:
        loss = upmax([R(1), z.root(d - 1) ** (n // 2 - 3)])
    return C.upper(), loss.upper()


def infinity(M):
    return upmax(sum((v.abs_upper() for v in row), R(0)) for row in M.tolist())


def test(row, n, scale=10, order=23, pre=10, keep=17, log=False):
    if abs(row[1]) == 2:
        order = pre = keep = 0
    d = row[0]
    target = read(row, n, scale)
    x = predictor(n, row, target, order)
    key = [Poly([a, b]) for a, b in zip(*target)]
    f, J, g = jac(n, x, key, d, Poly)
    N = len(x)
    H, G = hessian(n, x, key, d)
    delta = upmax(mag(v) for v in f)
    tail = upmax(
        sum((mag(v.right_shift(keep + 1)) for v in J[i * N : (i + 1) * N]), R(0))
        for i in range(N)
    )
    parts = [Matrix(N, N, [p[i] for p in J]) for i in range(keep + 1)]
    D = [parts[0].inv().mid()]
    I = Matrix(N, N, [int(i == j) for i in range(N) for j in range(N)])
    err = R(0)
    for k in range(pre + keep + 1):
        acc = Matrix(N, N)
        for j in range(max(0, k - keep), min(len(D), k + 1)):
            acc += D[j] * parts[k - j]
        if 0 < k <= pre:
            D.append(-(acc * D[0]).mid())
            acc += D[-1] * parts[0]
        err += infinity(I - acc if k == 0 else acc)
    norm = sum((infinity(v) for v in D), R(0))
    gap = err + norm * tail
    # Adaptive power-of-two test radius, never greater than the majorant radius.
    k = max(
        24, min(85, math.floor(-math.log2(max(1.0e-100, float((delta / H).sqrt())))))
    )
    eps = R(1) / (1 << k)
    guards = True
    for i, p in enumerate(g):
        gs = p[0] if i == 0 and n == 44 else abs(p[0])
        if not (gs > mag(p.right_shift(1)) + eps * G[i]):
            guards = False
    score = gap + norm * (delta / eps + H * eps)
    C, loss = perturbation_majorant(n, x, key, row[1], row[2], d, scale)
    transfer = 2 * C * loss * norm * (1 + 1 / eps)
    if guards and score < 1:
        assert C >= 1 and loss <= 2**40
        assert score + transfer / (R(2) ** 192) < 1
        assert transfer < R(2) ** 185

    if log:
        print(
            "test",
            row[:5],
            "δ,H,norm,gap,err,tail,score,guards",
            *[float(t) for t in (delta, H, norm, gap, err, tail, score)],
            guards,
            "transfer",
            float(transfer),
            "loss",
            float(loss),
            "exp",
            k,
            flush=True,
        )
    if not guards or not (score < 1):
        return None
    return int((score.upper() * 10**9).ceil().unique_fmpz())


def verify(data, n, verbose=False):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rows = json.loads(Path(data).read_text(encoding="utf-8-sig"))
    assert n in (44, 32)
    assert len(rows) == (93 if n == 44 else 61)
    levels = {}
    for row in rows:
        assert len(row) == (6 if n == 44 else 7)
        if n == 44:
            scale = 10
        else:
            scale = row.pop()
        assert type(scale) is int and scale > 0
        d, m, uz, left, right, seed = row
        assert all(type(t) is int for t in [d, m, uz, left, right, *seed])
        assert uz != 0 and abs(m) <= 2 and (abs(m) == 2 or left < right)
        read(row, n, scale)
        levels.setdefault(d, scale)
        assert levels[d] == scale
        if n == 32:
            assert scale == {2: 1, 3: 3, 4: 6}.get(d, 10)
    for d in range(2, n // 2 - 2):
        for m in range(-2, 3):
            es = sorted(
                (left, right)
                for j, b, u, left, right, seed in rows
                if j == d and b == m
            )
            if abs(m) == 2:
                assert es == [(0, 0)]
            else:
                assert es[0][0] == (-STEP if m == 0 else 0) and es[-1][1] == STEP
                assert all(x[1] == y[0] for x, y in itertools.pairwise(es))
    print(
        "Checked full partition, signed scales and endpoints",
        len(rows),
        "records",
        flush=True,
    )
    vals = []
    for i, row in enumerate(rows):
        d, m = row[:2]
        pars = (12, 5, 10) if m == 0 and d >= 4 else (23, 10, 17)
        ans = test(row, n, levels[d], *pars, log=verbose)
        if ans is None or ans > 30_000_000:
            ans = test(row, n, levels[d], 32, 14, 24, log=verbose)
        if ans is None:
            ans = test(row, n, levels[d], 44, 18, 32, log=verbose)
        assert ans is not None, (i, row[:5])
        vals.append(ans)
        if m == 2:
            print("d", d, "complete, running max x 1e9 <=", max(vals), flush=True)
    print("Uniform scaled disturbances <=2^-192 also certified.")
    print("Independent Arb check PASS", n, len(vals), "max x 1e9 <=", max(vals))
    return vals


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("degree", type=int, choices=(32, 44))
    ap.add_argument("file", nargs="?")
    ap.add_argument("--verbose", action="store_true")
    opts = ap.parse_args()
    verify(
        opts.file or Path(__file__).with_name(f"odd-even{opts.degree}.json"),
        opts.degree,
        opts.verbose,
    )
