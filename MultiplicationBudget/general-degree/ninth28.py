"""Independent 28-row section of the ninth-power seven-product limit.
Requires python-flint. No import of a primal 35-row evaluator or inclusion code.
"""

import argparse
from concurrent.futures import ProcessPoolExecutor
from itertools import pairwise
from pathlib import Path

from flint import arb_mat, ctx
from flint import fmpq as Q
from flint import fmpz as Z
from flint import fmpz_mat as M
from flint import fmpz_poly as P

N = 28
ROWS = [32, *range(30, 4, -1), 3]
assert len(ROWS) == N
SIDES = ((2, 1), (2, -1), (1, 1), (0, 1), (0, -1))


def plus(*terms):
    a = {}
    for s, p in terms:
        for i, x in p.items():
            a[i] = a.get(i, 0) + s * x
    return a


class Tangent:
    """Five scalar directions for the solved top coefficients."""

    __slots__ = ("d", "v")

    def __init__(self, v, d=None):
        self.v, self.d = v, (d or {})

    def __add__(self, y):
        if isinstance(y, Tangent):
            return Tangent(self.v + y.v, plus((1, self.d), (1, y.d)))
        return Tangent(self.v + y, self.d)

    __radd__ = __add__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        if isinstance(y, Tangent):
            return Tangent(self.v * y.v, plus((self.v, y.d), (y.v, self.d)))
        return Tangent(self.v * y, plus((y, self.d)))

    __rmul__ = __mul__

    def __truediv__(self, y):
        return Tangent(self.v / y, {l: r / y for l, r in self.d.items()})


def section(x, abc, flat, unit, ordinary=False, jac=False):
    # flat means h=0. Otherwise delta is fixed at -3/77.
    a0, a1, _ = abc

    def product(P, Q):
        # Collect upper U powers before reduction. In ordinary mode U^4=Z.
        r = {}
        upper = {}
        for i, p in P.items():
            for j, q in Q.items():
                k = i + j
                out = r if ordinary or i % 4 + j % 4 < 4 else upper
                out[k] = out.get(k, 0) + p * q
        for k in reversed(range(4, max(upper, default=3) + 1)):
            if k not in upper:
                continue
            v = upper[k]
            for n, y in enumerate(abc, 2):
                ii = k - n
                out = upper if k % 4 == 2 and n == 2 else r
                out[ii] = out.get(ii, 0) + v * y
        return r

    def variable(i):
        return Tangent(x[i], {i: unit}) if jac else x[i]

    def constant(n):
        return Tangent(n * unit) if jac else n * unit

    def coeff(q):
        return q.v if jac else q

    def vals(p):
        return {k: coeff(v) for k, v in p.items()}

    def dif(p, i):
        return {k: v.d[i] for k, v in p.items() if i in v.d}

    h, delta = (constant(0), variable(0)) if flat else (variable(0), constant(-3) / 77)
    v, r, u, l = map(variable, (1, 6, 7, 8))
    b = (
        2 * h * h * a0 / 3
        + 7 * h * r / 3
        + 2 * v * v / 3
        - u
        - 32 * h * h * h * int(ordinary) / 27
    ) / 3
    j = (2 * h * h * a1 / 3 + 7 * v * r / 3 - l + 8 * h * h * v * int(ordinary) / 9) / 3
    k = (
        -8 * h * h * h * a1 / 27
        + 16 * h * h * v * a0 / 9
        - h * j
        + 35 * h * v * r / 9
        + h * l
        - b * v
        - 8 * v * v * v / 27
        + v * u
        - 32 * h * h * h * v * int(ordinary) / 9
    ) / 3
    H = {8: constant(1), 6: h, 5: v, 3: 7 * h * v / 3}
    T = {12: constant(1), 10: -h / 3, 9: -v / 3, 7: -h * v / 3, 6: b, 5: j, 3: k}
    E = {4: 1 - delta, 2: -(1 + 7 * delta) * h / 3, 1: -(1 + 7 * delta) * v / 3}
    HH, TT, EE = map(vals, (H, T, E))
    basis = [TT, HH, {4: unit}, {2: unit}, {1: unit}, {0: unit}]

    def span(i, lo=0, hi=6):
        return plus(*zip(x[i : i + hi - lo], basis[lo:hi], strict=True))

    A = plus((1, TT), (1, span(2, 1, 5)))
    B = plus((1, HH), (1, span(6, 2, 5)))
    D = plus((coeff(delta), HH), (1, span(9, 2, 5)))
    a, c = x[12:14]
    DE = product(D, EE)
    F = plus((1, product(D, B)), (1, product(A, EE)), (a, DE), (1, span(14)))
    G = plus((1, product(A, B)), (c, DE), (1, span(20)))
    Y = plus((1, product(F, G)), (x[26], TT), (x[27], HH))
    y = [Y[i] for i in ROWS]
    if not jac:
        return y
    # Adjoint of the two final factors in the reduced quotient algebra.
    FC = plus((a, G), (c, F))
    A0 = plus((1, product(G, EE)), (1, product(F, B)))
    B0 = plus((1, product(G, D)), (1, product(F, A)))
    D0 = plus((1, product(G, B)), (1, product(FC, EE)))
    E0 = plus((1, product(G, A)), (1, product(FC, D)))
    T0 = plus((1, A0), (x[14], G), (x[20], F), (x[26], basis[-1]))
    H0 = plus(
        (x[2], A0),
        (1, B0),
        (coeff(delta), D0),
        (x[15], G),
        (x[21], F),
        (x[27], basis[-1]),
    )
    col = [None, None]
    for a0col, lo, hi in [(A0, 1, 5), (B0, 2, 5), (D0, 2, 5)]:
        col.extend(product(a0col, f) for f in basis[lo:hi])
    col.extend([product(G, DE), product(F, DE)])
    for p in (G, F):
        col.extend(product(p, f) for f in basis)
    col.extend([TT, HH])
    for i in (0, 1, 6, 7, 8):
        col[i] = plus(
            (1, col[i] or {}),
            (1, product(T0, dif(T, i))),
            (1, product(H0, dif(H, i))),
            (1, product(E0, dif(E, i))),
        )
    if flat:
        col[0] = plus((1, col[0]), (1, product(D0, HH)))
    assert len(col) == N
    return y, [[p.get(i, 0 * unit) for p in col] for i in ROWS]


def guard(x, flat):
    h_or_delta, v = x[:2]
    r, u, l = x[6:9]
    a, c = x[12:14]
    z = [v, a * a + 4 * c]
    if flat:
        z.extend(
            [
                3 + 77 * h_or_delta,
                u * (2 * l - 14 * r * v / 3) + v * v * (70 * r * v / 27 - 7 * l / 3),
            ]
        )
    else:
        z.append(h_or_delta)
    return z


def convert(data, scale):
    z = [Q(t, scale) for t in data]
    m, t = z[19:21]
    flat = not z[0]
    means = [t * z[i] + (1 - t) * z[i + 7] for i in range(5, 12)]
    x = [m * (z[5] - z[12]) if flat else z[0], z[4], *means]
    x.extend(m * (z[i] - z[i + 7]) for i in range(6, 9))
    x.extend([(1 - 2 * t) / m, t * (1 - t) / (m * m), *z[21:35]])
    assert len(x) == N
    return x, flat


# The bivariate predictor uses an integer polynomial with separate bands
# for each total degree. Remainders and all majorants are integers.
W = Z(1) << 100
DEG = 8
BAND = 2 * DEG + 1
CUT = (BAND + 1) * DEG + 1
COUNT = (DEG + 1) * (DEG + 2) // 2


def up(x):
    return (x + W - 1) // W


def coeffsum(f):
    return sum(abs(v) for v in f.coeffs())


class Taylor:
    __slots__ = ("factor", "norm", "p", "r")
    stage = 0

    def __init__(self, p, r=0):
        self.p = p if isinstance(p, P) else P([p])
        self.r = r
        self.norm = None
        self.factor = (
            0
            if not self.p and not self.r
            else (1 if not self.r and self.p.degree() == 0 and self.p[0] == W else None)
        )

    def mass(self):
        if self.norm is None:
            self.norm = coeffsum(self.p) + self.r
        return self.norm

    def __neg__(self):
        return Taylor(-self.p, self.r)

    def __add__(self, b):
        if isinstance(b, Taylor):
            return Taylor(self.p + b.p, self.r + b.r)
        return Taylor(self.p + W * b, self.r)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __truediv__(self, n):
        assert type(n) is int and n > 0
        return Taylor(
            self.p // n, COUNT + (self.r + n - 1) // n if self.stage < 0 else 0
        )

    def __mul__(self, b):
        if not isinstance(b, Taylor):
            assert type(b) is int
            return Taylor(self.p * b, abs(b) * self.r)
        if self.factor is not None:
            return self if not self.factor else b
        if b.factor is not None:
            return b if not b.factor else self
        if self.stage >= 0:
            return Taylor(self.p.mul_low(b.p, (BAND + 1) * self.stage + 1) // W)
        exact = self.p * b.p
        tail = coeffsum(exact.right_shift(CUT))
        err = tail + self.mass() * b.r + (b.mass() - b.r) * self.r
        return Taylor(exact.truncate(CUT) // W, COUNT + up(err))

    __rmul__ = __mul__


class Major:
    """Absolute size at the predictor, and first and higher parts in errors."""

    __slots__ = ("a", "b", "c")

    def __init__(self, a, b=0, c=0):
        self.a, self.b, self.c = a, b, c

    def __neg__(self):
        return self

    def __add__(self, y):
        if type(y) is int:
            return Major(self.a + W * abs(y), self.b, self.c)
        return Major(self.a + y.a, self.b + y.b, self.c + y.c)

    __radd__ = __add__
    __sub__ = __add__
    __rsub__ = __add__

    def __mul__(self, y):
        if type(y) is int:
            n = abs(y)
            return Major(n * self.a, n * self.b, n * self.c)
        high = self.c * (y.a + y.b + y.c) + self.b * (y.b + y.c) + self.a * y.c
        return Major(up(self.a * y.a), up(self.b * y.a + self.a * y.b), up(high))

    __rmul__ = __mul__

    def __truediv__(self, n):
        assert type(n) is int and n > 0
        return Major(*((s + n - 1) // n for s in (self.a, self.b, self.c)))


def eye():
    return M([[int(i == j) for i in range(N)] for j in range(N)])


def magnitude(X):
    return M(X.nrows(), X.ncols(), [abs(v) for v in X.entries()])


def vec(x):
    return M(N, 1, list(x))


def positions(d):
    return [(d, j) for j in range(d + 1)]


def slot(d, j):
    return BAND * d + j


def solid(d):
    return [a for i in range(d + 1) for a in positions(i)]


def propose(x, abc, flat, ordinary, rhs):
    Taylor.stage = 0
    ctx.prec = 205
    for it in range(2):
        y, J = section(x, abc, flat, Taylor(W), ordinary, True)
        J0 = M([[p.p[0] for p in row] for row in J])
        inv = (arb_mat(J0).inv() * W**2).mid().entries()
        B = M(N, N, [v.floor().unique_fmpz() for v in inv])
        if not it:
            y[-1] -= rhs
            step = B * vec(a.p[0] for a in y)
            for a, delta in zip(x, step.entries(), strict=True):
                a.p[0] -= delta // W
                a.factor = None
    for d in range(1, DEG + 1):
        Taylor.stage = d
        y = section(x, abc, flat, Taylor(W), ordinary)
        ids = [slot(*z) for z in positions(d)]
        step = B * M([[r.p[j] for j in ids] for r in y])
        for i, r in enumerate(x):
            for k, j in enumerate(ids):
                r.p[j] = -step[i, k] // W
    return B


def enclose(Y, J, B):
    # D=I-BJ. Use an affine preconditioner R=(I+linear(D))B.
    J = [v for row in J for v in row]
    Id = eye()
    err = magnitude(B) * M(N, N, [v.r for v in J])
    D = {}
    for z in solid(DEG):
        p = slot(*z)
        D[z] = -(B * M(N, N, [v.p[p] for v in J]))
    D[0, 0] += Id * W**2
    x, y = D[1, 0], D[1, 1]
    L = (Id * W**2 + magnitude(x) + magnitude(y)) * err
    for d, j in solid(DEG + 1):
        h = D[d, j] * W**2 if d != 1 and d <= DEG else M(N, N)
        if j < d:
            h += x * D[d - 1, j]
        if j > 0:
            h += y * D[d - 1, j - 1]
        L += magnitude(h)
    R = magnitude(B) * W**2 + magnitude(x * B) + magnitude(y * B)
    E = R * vec(z.mass() for z in Y)
    return L, R, E


def check(row, ordinary=False):
    f, i, j, s, *data = row
    seed, flat = convert(data, 10**14 if ordinary else 2**50)
    target = Taylor(W if ordinary else data[-1] * (W // 2**50))
    x = [Taylor((W * u).floor()) for u in seed]
    abc = [Taylor(0) for _ in range(3)]
    if not ordinary:
        fixed, sign = SIDES[f]
        abc[fixed] = Taylor(sign * W)
        ids = [u for u in range(3) if u != fixed]
        for d, n in enumerate((i, j)):
            p = P([(W // 2048) * (2 * n + s)])
            p[slot(1, d)] = (W // 2048) * s
            abc[ids[d]] = Taylor(p)
    B = propose(x, abc, flat, ordinary, target)
    Taylor.stage = -1
    Y, J = section(x, abc, flat, Taylor(W), ordinary, True)
    Y[-1] -= target
    L, R, E = enclose(Y, J, B)
    guards = guard(x, flat)
    a = [p.mass() for p in x]
    domain = [Major(v.mass()) for v in abc]
    rr = [0] * N
    for step in range(40):
        if max(rr) > W:
            raise ValueError("No small radius", step)
        z = [Major(p, q) for p, q in zip(a, rr, strict=True)]
        extra = (
            vec(u.c for u in section(z, domain, flat, Major(W), ordinary))
            if step
            else M(N, 1)
        )
        lhs = (E + R * extra) * W + L * vec(rr)
        new = [(v + W**4 - 1) // W**4 for v in lhs.entries()]
        if step and all(a < b for a, b in zip(new, rr, strict=True)):
            g = []
            for idx, (v, u) in enumerate(zip(guards, guard(z, flat), strict=True)):
                gap = 2 * abs(v.p[0]) - v.mass() - u.b - u.c
                if not gap > 0 or (idx == 1 and v.p[0] < 0):
                    raise ValueError("guard", idx, float(Q(gap, W)))
                g.append(gap)
            loss = max((a * 10**9 + b - 1) // b for a, b in zip(new, rr, strict=True))
            return flat, step, int(loss), int(min(g))
        rr = [
            max(a, (9 * b + 7) // 8 + W // 10**22) for a, b in zip(rr, new, strict=True)
        ]
    raise ValueError("No inclusion", step)


def cover(rows):
    assert {r[0] for r in rows} == set(range(5))
    for f, (axis, _) in enumerate(SIDES):
        u, v = [0 if i == 1 else -1024 for i in range(3) if i != axis]
        z = [r[1:4] for r in rows if r[0] == f]
        left = sorted(set([u, 1024] + [x for a, _, s in z for x in (a, a + s)]))
        assert left[0] == u and left[-1] == 1024
        for p, q in pairwise(left):
            j = v
            for b, s in sorted((b, s) for a, b, s in z if a <= p and a + s >= q):
                assert b == j and s > 0
                j += s
            assert j == 1024
    assert all(len(r) == 40 and r[3] > 0 and r[-1] and r[23] for r in rows)


def work(row):
    if not __debug__:
        raise RuntimeError("assertions required")
    try:
        return check(row)
    except ValueError as err:
        return str(err)


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    ap = argparse.ArgumentParser()
    ap.add_argument("file", type=Path)
    ap.add_argument("--jobs", type=int, default=1)
    args = ap.parse_args()
    rows = [
        list(map(int, s.split()))
        for s in args.file.read_text(encoding="ascii").splitlines()
    ]
    cover(rows)
    print("Five faces:", len(rows), "squares")
    outcomes = []
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for idx, ans in enumerate(pool.map(work, rows)):
            outcomes.append(ans)
            if isinstance(ans, str):
                print("FAILED", idx, rows[idx][:4], ans, flush=True)
            elif idx % 50 == 49:
                print(idx + 1, "processed", flush=True)
    for f in range(5):
        good = [
            y
            for r, y in zip(rows, outcomes, strict=True)
            if r[0] == f and not isinstance(y, str)
        ]
        print(
            "face",
            f,
            "accepted",
            len(good),
            "h=0",
            sum(1 for y in good if y[0]),
            "steps",
            max(y[1] for y in good),
            "inclusion x 1e9 <=",
            max(y[2] for y in good),
            "guard x 1e9 >=",
            min(y[3] for y in good) * 10**9 // W,
        )
    assert all(not isinstance(v, str) for v in outcomes)
    print("PASS")


if __name__ == "__main__":
    main()
