"""Two-variable implicit covers. Python 3.11+, python-flint 0.9.0.
No machine floats participate in any acceptance decision.
"""

import sys
from itertools import pairwise, product
from pathlib import Path

from flint import arb, arb_mat, arb_series, ctx
from flint import arb_poly as Poly

if not __debug__:
    raise RuntimeError("Run with assertions.")
ctx.prec = 156
chart = "s"


HALF = arb("0.5")


def eqs(z, par, j, half=HALF):
    G, J, U, V, Y, L, t = z
    A, B, C = par
    p2 = G + Y * V - L * U - 2 * Y
    p1 = J + G - L * V - 2 * U
    if j == 13:
        p1 = p1 - t**2 * Y * (-2 * J + 2 * V + 2 * U - 4 * L) * C * half * half * half
    p0 = p2 + Y * J - L * G - 2 * Y * V - U * U * half
    o = 2 * L * p0 + 4 * Y * p1 + 2 * U * p2 + 2 * Y * V * J + G * G
    o6 = 2 * U * p0 + 2 * Y * V * p1 + 2 * G * p2 + Y * J * J
    o5 = 2 * V * p0 + 2 * G * p1 + 2 * J * p2
    o3 = 2 * J * p0 + 2 * p1 * p2
    f0 = 2 * (-p1 - p2 + L * J + 2 * G + U * V)
    f1 = -2 * p0 - 2 * Y * p1 + 2 * L * p2 + 4 * Y * J + 2 * U * G + Y * V * V
    f2 = 2 * (-p0 + L * p1 + 2 * p2 + U * J + V * G)
    f3 = 2 * (2 * p0 + U * p1 + V * p2 + G * J)
    s = U - Y - 1 + 2 * L
    v = V + 1 + 2 * L
    h = J + Y + 2 - 6 * L
    r = -2 * J + 2 * V + 2 * U - 4 * L
    c8 = t**7 * Y**4 * r * A
    c6 = t**9 * Y**5 * r * B
    if j == 7:
        f3 = f3 + t**8 * Y**4 * r * C
    elif j == 9:
        f2 = f2 + t**6 * Y**3 * r * C
    elif j == 11:
        f0 = f0 + t**4 * Y**2 * r * C * half * half
    elif j != 13:
        raise ValueError(j)
    o = o + c8
    E = o6 + 2 * o + c6
    W = h + 3 * s + 3 * v
    an = W - 4 * v
    bn = W - 4 * s
    return [
        f0,
        f1,
        f2,
        f3,
        2 * v * E - o * W,
        s * (o5 + 2 * o) - v * E,
        (
            s * (o3 - 6 * o) - h * E
            if chart == "s"
            else v * (o3 - 6 * o) - h * (o5 + 2 * o)
        ),
    ], [
        Y,
        s,
        v,
        r,
        W,
        16 * s * v + 8 * s * an + 8 * v * bn + 6 * an * bn,
        16 * s * v + 2 * an * bn,
        t * r,
    ]


class Dual:
    __slots__ = ("v", "x")

    def __init__(self, x, v):
        self.x = x
        self.v = v

    def __add__(x, y):
        if not isinstance(y, Dual):
            return Dual(x.x + y, x.v)
        return Dual(x.x + y.x, [a + b for a, b in zip(x.v, y.v)])

    __radd__ = __add__

    def __neg__(x):
        return Dual(-x.x, [-v for v in x.v])

    def __sub__(x, y):
        return x + (-y)

    def __rsub__(x, y):
        return (-x) + y

    def __mul__(x, y):
        if not isinstance(y, Dual):
            return Dual(x.x * y, [a * y for a in x.v])
        return Dual(x.x * y.x, [a * y.x + b * x.x for a, b in zip(x.v, y.v)])

    __rmul__ = __mul__

    def __pow__(x, n):
        d = n * x.x ** (n - 1)
        return Dual(x.x**n, [a * d for a in x.v])

    def __truediv__(x, a):
        return Dual(x.x / a, [b / a for b in x.v])


def evaluate(z, par, j):
    X = [Dual(t, [int(i == h) for h in range(7)]) for i, t in enumerate(z)]
    r, g = eqs(X, par, j)
    return [a.x for a in r], [a.v for a in r], [a.x for a in g]


def asum(p):
    return sum((abs(c) for c in p.coeffs()), arb(0))


class Bound:
    # Operations in two variables to total degree N, with L1 upper error
    # for all discarded terms. Encode degree k with first exponent i by k*L+i.
    __slots__ = ("err", "norm", "p")
    cutoff = 0

    def __init__(self, p, err=0):
        if not isinstance(p, Poly):
            p = Poly([p])
        h = Bound.cutoff
        if p.length() > h:
            err = err + asum(p.right_shift(h))
            p = p.truncate(h)
        self.p = p
        self.norm = asum(p)
        self.err = err

    def full(self):
        return self.norm + self.err

    def __add__(x, y):
        if not isinstance(y, Bound):
            return Bound(x.p + y, x.err)
        return Bound(x.p + y.p, x.err + y.err)

    __radd__ = __add__

    def __neg__(x):
        return Bound(-x.p, x.err)

    def __sub__(x, y):
        return x + (-y)

    def __rsub__(x, y):
        return (-x) + y

    def __mul__(x, y):
        if not isinstance(y, Bound):
            return Bound(x.p * y, x.err * abs(y))
        return Bound(x.p * y.p, x.norm * y.err + x.err * y.full())

    __rmul__ = __mul__

    def __truediv__(x, y):
        assert y == 2
        return x * arb("0.5")

    def __pow__(x, n):
        if n == 1:
            return x
        a = x ** (n // 2)
        return a * a if n % 2 == 0 else a * a * x


class Absolute:
    # Univariate majorant with positive coefficients, to order 2.
    def __init__(self, x):
        self.p = x if isinstance(x, Poly) else Poly([abs(x)])

    def __add__(x, y):
        return Absolute(x.p + (y.p if isinstance(y, Absolute) else abs(y)))

    __radd__ = __add__
    __sub__ = __add__
    __rsub__ = __add__

    def __neg__(x):
        return x

    def __mul__(x, y):
        return Absolute(
            (x.p * (y.p if isinstance(y, Absolute) else abs(y))).truncate(3)
        )

    __rmul__ = __mul__

    def __pow__(x, n):
        return Absolute((x.p**n).truncate(3))


def target(signs, u, v):
    a, b, c = signs
    return [a * (1 - u) * (1 - v), b * u * (1 - v), c * v]


def predictor(j, signs, box, seed, n, L):
    u, v, h, k = box
    par = target(signs, u, v)
    z = [arb(x) for x in seed]
    for _ in range(4):
        f, J, _g = evaluate(z, par, j)
        mat = arb_mat(J).inv().mid()
        delta = (mat * arb_mat([[x] for x in f])).entries()
        z = [(x - y).mid() for x, y in zip(z, delta)]
    p = [Poly([a]) for a in z]
    X = Poly([u]) + Poly([h]).left_shift(L + 1)
    Y = Poly([v]) + Poly([k]).left_shift(L)
    params = target(signs, X, Y)
    old = ctx.cap
    try:
        for r in range(1, n + 1):
            ctx.cap = (r + 1) * L
            f, _g = eqs([arb_series(t) for t in p], [arb_series(t) for t in params], j)
            delta = mat * arb_mat([[b[r * L + i] for i in range(r + 1)] for b in f])
            for i in range(7):
                for h0 in range(r + 1):
                    p[i][r * L + h0] = -delta[i, h0].mid()
    finally:
        ctx.cap = old
    return p, params


def preconditioner(J, m, L):
    mats = {}
    inv = {}
    for r in range(m + 1):
        for i in range(r + 1):
            j = r - i
            k = r * L + i
            mats[i, j] = arb_mat([[f.p[k] for f in row] for row in J])
            if not r:
                inv[0, 0] = mats[0, 0].inv().mid()
                continue
            v = sum(
                (
                    inv[a, b] * mats[i - a, j - b]
                    for a in range(i + 1)
                    for b in range(j + 1)
                    if a + b < r
                ),
                arb_mat(7, 7),
            )
            inv[i, j] = (-v * inv[0, 0]).mid()
    B = [[Poly() for _ in range(7)] for _ in range(7)]
    for (r, s), a in inv.items():
        for i, row in enumerate(B):
            for h, e in enumerate(row):
                e[(r + s) * L + r] = a[i, h]
    return B


def residual(B, X):
    out = []
    for i, row in enumerate(B):
        norm = [asum(a) for a in row]
        e = []
        for j, col in enumerate(X):
            p = sum((a * b.p for a, b in zip(row, col)), Poly())
            if j == i:
                p = p - 1
            e.append(asum(p) + sum(x * b.err for x, b in zip(norm, col)))
        out.append((sum(e[:7]), e[7], norm))
    return out


def uppermax(vals):
    return max(x.upper() for x in vals)


def test(j, signs, box, seed, n=9, m=6):
    assert 2 <= m <= n
    L = 2 * n + 1
    p, params = predictor(j, signs, box, seed, n, L)
    Bound.cutoff = (n + 1) * L
    f, J, g = evaluate([Bound(z) for z in p], [Bound(t) for t in params], j)
    B = preconditioner(J, m, L)
    res = residual(B, list(zip(*J)) + [f])
    error = uppermax([x[1] for x in res])
    radius = 3 * error + arb("1e-38")
    z = [Absolute(Poly([asum(a) + radius, 1])) for a in p]
    fh, gh = eqs(z, [Absolute(asum(a)) for a in params], j)
    hbounds = [2 * w.p[2] for w in fh]
    q = uppermax(
        [d + radius * sum(a * b for a, b in zip(x, hbounds)) for d, _, x in res]
    )
    guards = [2 * abs(h.p[0]) - h.full() - radius * s.p[1] for h, s in zip(g, gh)]
    guards = [guards[h] for h in (0, (1 if chart == "s" else 2), 3, 7)]
    guards.append(g[-1].p[0])
    gap = min(x.lower() for x in guards)
    return q, radius, gap


def accepts(report):
    q, radius, gap = report
    return q < arb("0.6") and radius < arb("0.005") and gap > 0


GRID = 65536


def read(j):
    path = Path(__file__).with_name("cells" + str(j) + ".txt")
    for line in path.read_text(encoding="ascii").splitlines():
        data = line.split()
        assert len(data) == 17
        signs = tuple(map(int, data[:3]))
        center = tuple(map(int, data[3:7]))
        mode = data[7]
        n, m = map(int, data[8:10])
        assert signs in set(product((-1, 1), repeat=3)) and mode in ("s", "v")
        assert 2 <= m <= n <= 14 and all(arb(q).is_finite() for q in data[10:])
        yield signs, center, mode, n, m, data[10:]


def covers(boxes):
    # Vertical slab test. All boxes are closed and use integer endpoints.
    intervals = []
    ticks = {0, GRID}
    for u, v, h, k in boxes:
        assert h > 0 and k > 0
        assert 0 <= u - h < u + h <= GRID and 0 <= v - k < v + k <= GRID
        intervals.append((u - h, u + h, v - k, v + k))
        ticks.update([u - h, u + h])
    ticks = sorted(ticks)
    for left, right in pairwise(ticks):
        top = 0
        for a, b in sorted(
            (v, w) for x, y, v, w in intervals if x <= left and right <= y
        ):
            assert a <= top
            top = max(top, b)
        assert top == GRID


def replay(j):
    global chart
    cells = list(read(j))
    maxq = arb(0)
    maxr = arb(0)
    mingap = arb(1)
    for sig in product((-1, 1), repeat=3):
        arr = [b for b in cells if b[0] == sig]
        covers([b[1] for b in arr])
        for signs, center, mode, n, m, seed in arr:
            chart = mode
            q, r, gap = test(j, signs, [arb(x) / GRID for x in center], seed, n, m)
            assert q.is_finite() and r.is_finite() and gap.is_finite()
            assert accepts((q, r, gap)), (j, signs, center, q, r, gap)
            maxq = max(maxq, q)
            maxr = max(maxr, r.upper())
            mingap = min(mingap, gap)
        print("Axis", j, "octant", sig, "boxes", len(arr), "passed", flush=True)
    print("Axis", j, "all", len(cells), "boxes passed.")
    print("Bounds for contraction, radius, guard", maxq, maxr, mingap, flush=True)


if __name__ == "__main__":
    for index in list(map(int, sys.argv[1:])) or [7, 9, 11, 13]:
        replay(index)
