"""Independent integer inclusion check, using sparse forward derivatives."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from quartic_power_check import (
    D0,
    FACES,
    ORDER,
    Form,
    Matrix,
    Poly,
    Radius,
    W,
    arb_mat,
    ceil,
    criterion,
    ctx,
    flatten,
    pairs,
    partition,
    slot,
    square,
)

N = 35


class Jet:
    """One value and its sparse derivatives."""

    __slots__ = ("d", "v")

    def __init__(self, v, d=None):
        self.v = v
        self.d = d if d is not None else {}

    def __neg__(self):
        return Jet(-self.v, {j: -a for j, a in self.d.items()})

    def __add__(self, y):
        if not isinstance(y, Jet):
            return Jet(self.v + y, self.d)
        D = self.d.copy()
        for j, a in y.d.items():
            D[j] = D.get(j, 0) + a
        return Jet(self.v + y.v, D)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        if not isinstance(y, Jet):
            return Jet(self.v * y, {j: a * y for j, a in self.d.items()})
        D = {j: a * y.v for j, a in self.d.items()}
        for j, a in y.d.items():
            D[j] = D.get(j, 0) + self.v * a
        return Jet(self.v * y.v, D)

    __rmul__ = __mul__

    def __truediv__(self, k):
        def div(x):
            return (Form(W * x) if isinstance(x, int) else x) / k

        return Jet(div(self.v), {j: div(a) for j, a in self.d.items()})


def model(x, abc, jac=False):
    if jac:
        x = [Jet(y, {i: 1} if i < N else {}) for i, y in enumerate(x)]
        abc = [Jet(y) for y in abc]

    def lin(*terms):
        R = {}
        for factor, p in terms:
            for i, q in p.items():
                R[i] = R.get(i, 0) + factor * q
        return R

    def mul(x, y, cut=0):
        R = {}
        for i, u in x.items():
            for j, v in y.items():
                z = i // 4 + j // 4
                if z < cut:
                    continue
                if z not in R:
                    R[z] = [0] * 7
                R[z][i % 4 + j % 4] += u * v
        out = {}
        for z, row in R.items():
            for i in (6, 5, 4):
                if row[i]:
                    for j, c in enumerate(abc):
                        row[i - 2 - j] += row[i] * c
            for i, v in enumerate(row[:4]):
                if v:
                    out[4 * z + i] = v
        return out

    h, b, j, k, v = x[:5]
    H = {8: 1, 6: h, 5: v, 3: 7 * h * v / 3}
    T = {12: 1, 10: -h / 3, 9: -v / 3, 7: -h * v / 3, 6: b, 5: j, 3: k}
    old = [T, H, {4: 1}, {2: 1}, {1: 1}, {0: 1}]

    def span(start, lo, hi):
        return lin(*zip(x[start : start + hi - lo], old[lo:hi], strict=True))

    def V(i):
        return mul(lin((1, T), (1, span(i, 1, 5))), lin((1, H), (1, span(i + 4, 2, 5))))

    V1 = V(5)
    V2 = V(12)
    F = lin((x[19], V1), (-x[19], V2), (1, span(21, 0, 6)))
    G = lin((x[20], V1), (1 - x[20], V2), (1, span(27, 0, 6)))
    Y = lin((1, mul(F, G)), (x[33], T), (x[34], H))
    K = mul(mul(T, T, cut=3), G, cut=8)
    GG = mul(G, G, cut=8)
    values = [K[i] - K[40] * GG[i] for i in (38, 37, 35)]
    values += [Y[i] for i in range(36, 2, -1) if i not in (4, 35)]
    values[3] -= 1
    values[-1] -= x[35]
    if not jac:
        return values

    def form(v):
        return v if isinstance(v, Form) else Form(W * v)

    return [e.v for e in values], [
        [form(e.d.get(j, 0)) for j in range(N)] for e in values
    ]


def guard(x):
    t, v = x[20], x[4]

    def avg(j):
        return t * x[j] + (1 - t) * x[j + 7]

    u, p, rv = avg(10), avg(11), avg(9) * v
    return u * (2 * p - 14 * rv / 3) + v * v * (70 * rv / 27 - 7 * p / 3)


def check(row):
    k, i, j, s, data = row
    axis, sign = FACES[k]
    u = iter([i, j])
    abc = []
    w = W * s // 2048
    pos = 0
    for a in range(3):
        if a == axis:
            abc.append(Form(sign * W))
        else:
            p = Poly([W * next(u) // 1024 + w])
            p[D0 + pos] = w
            abc.append(Form(p))
            pos += 1
    assert len(data) == N + 1 and data[-1] != 0
    x = [Form(W * r // (1 << 50)) for r in data]
    Form.certify = False
    Form.degree = 0
    ctx.prec = 220
    _, J = model(x, abc, True)
    M = square(N, [z.p[0] for z in flatten(J)])
    inv = (arb_mat(M).inv() * (W * W)).mid()
    B = square(N, [q.floor().unique_fmpz() for q in inv.entries()])
    for d in range(1, ORDER + 1):
        Form.degree = d
        Y = model(x, abc)
        co = [slot(*p) for p in pairs(d)]
        step = B * Matrix([[z.p[m] for m in co] for z in Y])
        for i in range(N):
            for l, c in enumerate(co):
                x[i].p[c] = -step[i, l] // W
    Form.certify = True
    Y, J = model(x, abc, True)
    C, R, delta = criterion(Y, J, B)
    u = [z.total() for z in x]
    ext = [Radius(z.total()) for z in abc]
    cur = [0] * N
    for it in range(50):
        if max(cur) > W:
            raise RuntimeError("radius")
        zz = [Radius(a, b) for a, b in zip(u, [*cur, 0], strict=True)]
        for i in (19, 4):
            assert 2 * abs(x[i].p[0]) > u[i] + cur[i]
        if 2 * abs(x[0].p[0]) <= u[0] + cur[0]:
            G = guard(x)
            D = guard(zz)
            assert 2 * abs(G.p[0]) > G.total() + D.b + D.c
        E = Matrix(N, 1)
        if it:
            E = Matrix(N, 1, [z.c for z in model(zz, ext)])
        v = (delta + R * E) * W + C * Matrix(N, 1, cur)
        rr = [ceil(z, W**4) for z in v.entries()]
        if it and all(t < s for t, s in zip(rr, cur, strict=True)):
            return it, int(
                max(ceil(10**8 * t, s) for t, s in zip(rr, cur, strict=True))
            )
        cur = [
            max(t, ceil(57 * s, 50) + W // 10**19) for t, s in zip(cur, rr, strict=True)
        ]
    raise RuntimeError("inclusion")


def examine(row):
    try:
        return check(row)
    except Exception as exc:
        raise ValueError(row[:4]) from exc


def rows():
    for line in (
        Path(__file__).with_name("ninth44.txt").read_text(encoding="ascii").splitlines()
    ):
        a = list(map(int, line.split()))
        yield (*a[:4], a[4:])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=1)
    args = ap.parse_args()
    data = list(rows())
    partition(data)
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        answers = []
        for i, res in enumerate(pool.map(examine, data), 1):
            answers.append(res)
            if i % 100 == 0:
                print(i, "squares verified", flush=True)
    print(
        "all",
        len(answers),
        "squares passed",
        max(c for c, q in answers),
        "steps, maximum ratio times 10^8 <=",
        max(q for c, q in answers),
    )
