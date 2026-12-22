"""Arbitrary precision integer checks in the two independent quartic algebras."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

from flint import arb_mat, ctx
from flint import fmpz as Z
from flint import fmpz_mat as Matrix
from flint import fmpz_poly as Poly

ORDER = 8
POWER = 128
W = Z(1) << POWER
D0 = 2 * ORDER + 1
ACTIVE = list(range(5)) + list(range(6, 37))
SLOTS = [j for j in range(40, 2, -1) if j not in (4, 39)]
SIXS = [j for j in range(28, 2, -1) if j not in (4, 27)]
FACES = [(2, 1), (2, -1), (1, 1), (0, 1), (0, -1)]


def slot(i, j):
    return D0 * (i + j) + j


def pairs(n):
    return [(n - i, i) for i in range(n + 1)]


def ceil(a, b=W):
    return (a + b - 1) // b


def norm(p):
    return sum(abs(v) for v in p.coeffs())


class Form:
    """P/W plus a remainder of magnitude at most e/W."""

    __slots__ = ("cached", "e", "p")
    degree = ORDER
    certify = True

    def __init__(self, p, e=0):
        self.p = p if isinstance(p, Poly) else Poly([Z(p)])
        self.e = e
        self.cached = None

    def size(self):
        if self.cached is None:
            self.cached = norm(self.p)
        return self.cached

    def total(self):
        return self.size() + self.e

    def __add__(self, y):
        if isinstance(y, Form):
            return Form(self.p + y.p, self.e + y.e)
        if not y:
            return self
        return Form(self.p + W * y, self.e)

    __radd__ = __add__

    def __neg__(self):
        return Form(-self.p, self.e)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __truediv__(self, d):
        assert type(d) is int and d > 0
        return Form(
            self.p // d,
            ceil(self.e, d) + (ORDER + 1) * (ORDER + 2) // 2 if self.certify else 0,
        )

    def __mul__(self, y):
        if not isinstance(y, Form):
            assert isinstance(y, (int, Z))
            if not y:
                return 0
            if y == 1:
                return self
            return Form(self.p * y, self.e * abs(y))
        cut = (D0 + 1) * self.degree + 1
        if not self.certify:
            return Form(self.p.mul_low(y.p, cut) // W)
        t = self.p * y.p
        tail = norm(t.right_shift(cut))
        err = tail + self.total() * y.e + self.e * y.size()
        return Form(t.truncate(cut) // W, ceil(err) + (ORDER + 1) * (ORDER + 2) // 2)

    __rmul__ = __mul__


class Radius:
    """Majorants of constant, degree one and higher terms in the error variables."""

    __slots__ = ("a", "b", "c")

    def __init__(self, a, b=0, c=0):
        self.a, self.b, self.c = a, b, c

    def __neg__(self):
        return self

    def __add__(self, y):
        if not isinstance(y, Radius):
            if not y:
                return self
            y = Radius(abs(y) * W)
        return Radius(self.a + y.a, self.b + y.b, self.c + y.c)

    __radd__ = __add__
    __sub__ = __add__
    __rsub__ = __add__

    def __mul__(self, y):
        if not isinstance(y, Radius):
            if not y:
                return 0
            k = abs(y)
            return Radius(self.a * k, self.b * k, self.c * k)
        return Radius(
            ceil(self.a * y.a),
            ceil(self.a * y.b + self.b * y.a),
            ceil(self.a * y.c + self.c * y.a + (self.b + self.c) * (y.b + y.c)),
        )

    __rmul__ = __mul__

    def __truediv__(self, y):
        assert type(y) is int and y > 0
        return Radius(ceil(self.a, y), ceil(self.b, y), ceil(self.c, y))


def add(*terms):
    out = {}
    for a, p in terms:
        for j, b in p.items():
            out[j] = out.get(j, 0) + a * b
    return out


def model32(x, mul, jac, lead=0):
    h, p, j, k, v, t = x[:6]
    H = {8: 1, 6: h, 5: v, 3: 5 * h * v / 2 + lead}
    T = {12: 1, 10: -h / 2, 9: -v / 2, 7: -h * v / 2 + lead, 6: p, 5: j, 3: k}
    V = [H, {4: 1}, {2: 1}, {1: 1}, {0: 1}]

    def lin(i, lo):
        return add(*zip(x[i : i + 5 - lo], V[lo:], strict=True))

    A = add((1, T), (1, lin(6, 0)))
    K = add((1, H), (1, lin(11, 1)))
    L = lin(15, 0)
    R = lin(20, 1)
    plus = add((1, A), (1, L))
    minus = add((1, A), (-1, L))
    # Use the actual fifth and sixth products, without expanding the squares.
    fifth = add((1, mul(K, minus)), (1, R))
    Y = add((1, mul(plus, fifth)), (x[24], K), (-1, {3: t}))
    val = [Y[i] for i in SIXS]
    if not jac:
        return val
    ka = mul(K, plus)
    dm = add((1, fifth), (1, ka))
    dn = add((1, fifth), (-1, ka))
    dk = add((1, mul(plus, minus)), (x[24], {0: 1}))
    dh = add((1, dk), (x[6], dm), (x[15], dn))

    def half(p):
        return {j: (Form(W * q) if type(q) is int else q) / 2 for j, q in p.items()}

    du = add((1, mul(dh, {6: 1, 3: 5 * v / 2})), (-1, half(mul(dm, {10: 1, 7: v}))))
    dv = add((1, mul(dh, {5: 1, 3: 5 * h / 2})), (-1, half(mul(dm, {9: 1, 7: h}))))
    cols = [du, mul(dm, {6: 1}), mul(dm, {5: 1}), mul(dm, {3: 1}), dv]
    for a, b in ((dm, 0), (dk, 1), (dn, 0), (plus, 1)):
        cols.extend(mul(a, j) for j in V[b:])
    cols.append(K)

    def term(e):
        return Form(W * e) if type(e) is int else e

    return val, [[term(col.get(i, 0)) for col in cols] for i in SIXS]


def model(x, abc, jac=False, zeta=0, lead=0):
    """Formal multiplication by collecting U^4 through U^6 in each Z block."""
    a, b, c = abc

    def mul(u, v):
        acc = {}
        for i, r in u.items():
            for j, s in v.items():
                k = i // 4 + j // 4
                if k not in acc:
                    acc[k] = [0] * 7
                acc[k][i % 4 + j % 4] += r * s
        for k in sorted(acc):
            row = acc[k]
            for h in (6, 5, 4):
                if row[h]:
                    row[h - 2] += a * row[h]
                    row[h - 3] += b * row[h]
                    row[h - 4] += c * row[h]
                    if zeta:
                        if k + 1 not in acc:
                            acc[k + 1] = [0] * 7
                        acc[k + 1][h - 4] += zeta * row[h]
        return {
            4 * k + h: q for k, row in acc.items() for h, q in enumerate(row[:4]) if q
        }

    if len(x) == 25:
        return model32(x, mul, jac, lead)
    assert len(x) == 37
    h, p, j, k, v, t = x[:6]
    H = {8: 1, 6: h, 5: v, 3: 7 * h * v / 3 + lead}
    T = {12: 1, 10: -h / 3, 9: -v / 3, 7: -h * v / 3 + lead, 6: p, 5: j, 3: k}
    V = [T, H, {4: 1}, {2: 1}, {1: 1}, {0: 1}]

    def lin(i, lo, hi):
        return add(*zip(x[i : i + (hi - lo)], V[lo:hi], strict=True))

    M = add((1, T), (1, lin(6, 1, 5)))
    R = add((1, H), (1, lin(10, 2, 5)))
    N = lin(13, 1, 5)
    K = lin(17, 1, 5)
    E = add((1, mul(R, R)), (-1, mul(K, K)))
    Q0 = add((1, mul(M, R)), (-1, mul(N, K)))
    F = add(
        (1, mul(M, M)), (-1, mul(N, N)), (x[21], E), (x[22], Q0), (1, lin(23, 0, 6))
    )
    G = add((1, Q0), (1, lin(29, 0, 6)))
    Y = add((1, mul(F, G)), (x[35], T), (x[36], H), (-1, {3: t}))
    val = [Y[i] for i in SLOTS]
    if not jac:
        return val
    fg = add((1, F), (x[22], G))
    dm = add((2, mul(M, G)), (1, mul(R, fg)))
    dr = add((2 * x[21], mul(R, G)), (1, mul(M, fg)))
    dn = add((-2, mul(N, G)), (-1, mul(K, fg)))
    dk = add((-2 * x[21], mul(K, G)), (-1, mul(N, fg)))
    dt = add((1, dm), (x[23], G), (x[29], F), (x[35], V[-1]))
    dh = add(
        (1, dr),
        (x[6], dm),
        (x[13], dn),
        (x[17], dk),
        (x[24], G),
        (x[30], F),
        (x[36], V[-1]),
    )

    def third(p):
        return {j: (Form(W * q) if type(q) is int else q) / 3 for j, q in p.items()}

    du = add((1, mul(dh, {6: 1, 3: 7 * v / 3})), (-1, third(mul(dt, {10: 1, 7: v}))))
    dv = add((1, mul(dh, {5: 1, 3: 7 * h / 3})), (-1, third(mul(dt, {9: 1, 7: h}))))
    cols = [du, mul(dt, {6: 1}), mul(dt, {5: 1}), mul(dt, {3: 1}), dv]
    for d, lower in [(dm, 1), (dr, 2), (dn, 1), (dk, 1)]:
        cols.extend(mul(d, k) for k in V[lower:5])
    cols.extend([mul(G, E), mul(G, Q0)])
    for d in (G, F):
        cols.extend(mul(d, k) for k in V)
    cols.extend([T, H])
    assert len(cols) == 36

    def scalar(v):
        if type(v) is int:
            return Form(W * v)
        assert isinstance(v, Form)
        return v

    return val, [[scalar(column.get(i, 0)) for column in cols] for i in SLOTS]


def abs_mat(Q0):
    return Matrix(Q0.nrows(), Q0.ncols(), [abs(x) for x in Q0.entries()])


def square(n, vals):
    return Matrix(n, n, list(vals))


def flatten(M):
    return [v for row in M for v in row]


def patch(row):
    face, i, j, s, data = row
    p, sign = FACES[face]
    vals = iter((i, j))
    width = W * s // 2048
    par = []
    axis = 0
    for k in range(3):
        if k == p:
            par.append(Form(sign * W))
        else:
            a = Poly([W * next(vals) // 1024 + width])
            a[D0 + axis] = width
            par.append(Form(a))
            axis += 1
    assert len(data) in (25, 37)
    centers = [Form(W * q.numerator // q.denominator) for q in data]
    assert centers[5].p[0] != 0
    return centers, par


def predictor(X, P):
    n0 = len(X) - 1
    Form.degree = 0
    Form.certify = False
    _, j = model(X, P, True)
    mat = square(n0, [t.p[0] for t in flatten(j)])
    inv = (arb_mat(mat).inv() * (W * W)).mid()
    B = square(n0, [v.floor().unique_fmpz() for v in inv.entries()])
    for n in range(1, ORDER + 1):
        Form.degree = n
        y = model(X, P)
        co = [slot(*u) for u in pairs(n)]
        step = B * Matrix([[s.p[m] for m in co] for s in y])
        for i, p in enumerate(j for j in range(n0 + 1) if j != 5):
            for k, l in enumerate(co):
                X[p].p[l] = (-step[i, k]) // W
    Form.certify = True
    return B


def criterion(Y, J, B):
    n0 = len(Y)
    # I-BJ in units W^2. The entrywise error matrix is also in units W^2.
    items = flatten(J)
    error = abs_mat(B) * square(n0, [j.e for j in items])
    I = Matrix([[int(i == j) for i in range(n0)] for j in range(n0)])
    powers = [u for i in range(ORDER + 1) for u in pairs(i)]
    D = {q: -(B * square(n0, [s.p[slot(*q)] for s in items])) for q in powers}
    D[0, 0] += I * (W * W)
    D1, D2 = D[1, 0], D[0, 1]
    # Apply I+D_1 to the preconditioned equation.
    # Its linear-in-error term is D-D_1+D_1*D.
    M = error * (W**2) + (abs_mat(D1) + abs_mat(D2)) * error
    for i, j in powers + pairs(ORDER + 1):
        t = Matrix(n0, n0)
        if i + j not in (1, ORDER + 1):
            t = D[i, j] * (W * W)
        if i:
            t += D1 * D[i - 1, j]
        if j:
            t += D2 * D[i, j - 1]
        M += abs_mat(t)
    R = abs_mat(B) * (W * W) + abs_mat(D1 * B) + abs_mat(D2 * B)
    delta = R * Matrix(n0, 1, [s.total() for s in Y])
    # M in W^4 units, R in W^3, delta in W^4.
    return M, R, delta


def check(row):
    X, P = patch(row)
    n0 = len(X) - 1
    B = predictor(X, P)
    Y, J = model(X, P, True)
    M, R, delta = criterion(Y, J, B)
    u = [t.total() for t in X]
    ext = [Radius(t.total()) for t in P]
    cur = [0] * n0
    for it in range(32):
        if max(cur) > W:
            raise ValueError("radius overflow")
        for i, m in [(0, 0), (4, 4)] + ([(21, 20)] if n0 == 36 else []):
            assert 2 * abs(X[i].p[0]) > u[i] + cur[m]
        assert n0 == 24 or X[21].p[0] > 0
        err = Matrix(n0, 1)
        if it:
            vals = [Radius(a) for a in u]
            for i, k in enumerate(j for j in range(n0 + 1) if j != 5):
                vals[k].b = cur[i]
            out = model(vals, ext)
            err = Matrix(n0, 1, [v.c for v in out])
        w = (delta + R * err) * W + M * Matrix(n0, 1, cur)
        rr = [ceil(q, W**4) for q in w.entries()]
        if it and all(t < s for t, s in zip(rr, cur)):
            return it, int(max(ceil(10**8 * a, b) for a, b in zip(rr, cur)))
        cur = [max(t, ceil(57 * s, 50) + W // 10**19) for s, t in zip(rr, cur)]
    raise ValueError("no strict inclusion")


def examine(row):
    if not __debug__:
        raise RuntimeError("enable assertions")
    ctx.prec = 220
    try:
        return check(row)
    except Exception as exc:
        raise ValueError(f"failed box {row[:4]}") from exc


def partition(rows):

    assert {r[0] for r in rows} == set(range(5))
    for face, (fixed, _) in enumerate(FACES):
        lo, hi = [0 if i == 1 else -1024 for i in range(3) if i != fixed]
        blocks = [row[1:4] for row in rows if row[0] == face]
        for i, j, s in blocks:
            assert all(type(x) is int for x in (i, j, s))
            assert s > 0 and lo <= i <= 1024 - s and hi <= j <= 1024 - s
        assert sum(s * s for i, j, s in blocks) == (1024 - lo) * (1024 - hi)
        for (i, j, s), (a, b, t) in combinations(blocks, 2):
            assert i + s <= a or a + t <= i or j + s <= b or b + t <= j


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ap = argparse.ArgumentParser()
    ap.add_argument("degree", type=int, choices=(32, 44))
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--progress", action="store_true")
    args = ap.parse_args()
    data = []
    dim = 24 if args.degree == 32 else 36
    for line in (
        Path(__file__)
        .with_name(f"qface{args.degree}.txt")
        .read_text(encoding="ascii")
        .splitlines()
    ):
        vals = list(map(int, line.split()))
        assert len(vals) == dim + 5 and vals[9]
        data.append([*vals[:4], [Q(r, 2**50) for r in vals[4:]]])
    groups = (
        [data]
        if dim == 36
        else [[row for row in data if row[4][5] * sg > 0] for sg in (1, -1)]
    )
    for group in groups:
        partition(group)
    print("Verified closed cover", len(data), "cells", flush=True)
    with ProcessPoolExecutor(max_workers=args.jobs) as workers:
        out = []
        for i, result in enumerate(workers.map(examine, data, chunksize=1)):
            out.append(result)
            if args.progress and i % 50 == 49:
                print(i + 1, "checked", flush=True)
    for k in range(5):
        sub = [res for res, a in zip(out, data, strict=True) if a[0] == k]
        print(
            "face",
            k,
            len(sub),
            "max steps",
            max(x[0] for x in sub),
            "max ratio x 1e8 at most",
            max(x[1] for x in sub),
            flush=True,
        )
    print("All", len(data), "arbitrary precision tests passed")


if __name__ == "__main__":
    main()
