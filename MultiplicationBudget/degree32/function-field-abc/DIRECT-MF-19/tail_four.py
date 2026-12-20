"""Uniform high-tail coverage. Run with the compiled tail_tube library as argument."""

import argparse
import ctypes as ct
from functools import lru_cache
from itertools import product
from pathlib import Path

from flint import arb, arb_mat, ctx
from flint import fmpq as Q
from flint import fmpq_mpoly_ctx as Ring

if not __debug__:
    raise RuntimeError("Enable assertions.")
HERE = Path(__file__).resolve().parent
GRID = 1 << 16
ctx.prec = 132


def eqs(z, par, mode, half=0.5):
    G, J, U, V, Y, L, t = z
    A, B, C, D = par
    p2 = G + Y * V - L * U - 2 * Y - t * Y * (-2 * J + 2 * V + 2 * U - 4 * L) * A * half
    p1 = J + G - L * V - 2 * U
    p1 = p1 - t**2 * Y * (-2 * J + 2 * V + 2 * U - 4 * L) * B * half
    p0 = p2 + Y * J - L * G - 2 * Y * V - U * U * half
    p0 = p0 - t**3 * Y**2 * (-2 * J + 2 * V + 2 * U - 4 * L) * C * half
    o = 2 * L * p0 + 4 * Y * p1 + 2 * U * p2 + 2 * Y * V * J + G * G
    o6 = 2 * U * p0 + 2 * Y * V * p1 + 2 * G * p2 + Y * J * J
    o5 = 2 * V * p0 + 2 * G * p1 + 2 * J * p2
    o3 = 2 * J * p0 + 2 * p1 * p2
    f0 = (
        2 * (-p1 - p2 + L * J + 2 * G + U * V)
        + t**4 * Y**2 * (-2 * J + 2 * V + 2 * U - 4 * L) * D
    )
    f1 = -2 * p0 - 2 * Y * p1 + 2 * L * p2 + 4 * Y * J + 2 * U * G + Y * V * V
    f2 = 2 * (-p0 + L * p1 + 2 * p2 + U * J + V * G)
    f3 = 2 * (2 * p0 + U * p1 + V * p2 + G * J)
    s = U - Y - 1 + 2 * L
    v = V + 1 + 2 * L
    h = J + Y + 2 - 6 * L
    r = -2 * J + 2 * V + 2 * U - 4 * L
    E = o6 + 2 * o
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
            if mode == "s"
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


# Scalar expression graph. Node 0 through 6 represent seven unknowns, 7..10 the inputs.
class Expr:
    def __init__(self, i):
        self.i = i

    def __add__(x, y):
        y = asexpr(y)
        if y.i == zero.i:
            return x
        if x.i == zero.i:
            return y
        return node(1, min(x.i, y.i), max(x.i, y.i))

    __radd__ = __add__

    def __neg__(x):
        if x.i == zero.i:
            return x
        return node(-1, x.i, 0)

    def __sub__(x, y):
        return x + (-asexpr(y))

    def __rsub__(x, y):
        return (-x) + y

    def __mul__(x, y):
        y = asexpr(y)
        if x.i == zero.i or y.i == zero.i:
            return zero
        if x.i == one.i:
            return y
        if y.i == one.i:
            return x
        return node(2, min(x.i, y.i), max(x.i, y.i))

    __rmul__ = __mul__

    def __pow__(x, n):
        assert isinstance(n, int) and n >= 1
        if n == 1:
            return x
        a = x ** (n // 2)
        return a * a if n % 2 == 0 else a * a * x


@lru_cache(None)
def node(op, a, b):
    v = Expr(len(tape))
    tape.append((op, a, b))
    return v


def asexpr(x):
    if isinstance(x, Expr):
        return x
    assert abs(2 * x) < 200 and int(2 * x) == 2 * x
    return node(0, int(2 * x), 0)


@lru_cache(None)
def deriv(i, j):
    if i < 11:
        return one if i == j else zero
    op, a, b = tape[i]
    if op == 0:
        return zero
    if op == -1:
        return -deriv(a, j)
    if op == 1:
        return deriv(a, j) + deriv(b, j)
    assert op == 2
    return Expr(a) * deriv(b, j) + Expr(b) * deriv(a, j)


@lru_cache(None)
def graph(mode):
    global tape, zero, one
    node.cache_clear()
    deriv.cache_clear()
    tape = [(9, i, 0) for i in range(11)]
    zero = asexpr(0)
    one = asexpr(1)
    sym = [Expr(i) for i in range(11)]
    rows, guards = eqs(sym[:7], sym[7:], mode, half=asexpr(0.5))
    count = len(tape)
    out = [s.i for s in rows + guards]
    out += [deriv(v.i, j).i for v in rows for j in range(7)]
    assert all(0 <= i < len(tape) for i in out)
    return tuple(tape), tuple(out), count


def angular(sign, mode):
    q = Q(1, 2)
    R = Ring.get(["G", "J", "U", "V", "b", "L", "t", "A", "B", "C", "D"])
    G, J, U, V, b, L, t, A, B, C, D = R.gens()
    ell = sign * t
    scale = ell * b
    coords = [G, J, U, V, b**2, L, t]
    par = [A, B, C, D]
    T = {
        12: R.constant(1),
        10: R.constant(-1),
        9: -b,
        8: L,
        7: 2 * b,
        6: U,
        5: b * V,
        4: G,
        3: b * J,
    }

    def square(i):
        return sum(x * T.get(i - k, 0) for k, x in T.items())

    # Exact inverse kappa times the common coefficient rescaling.
    r = -square(15) // b
    Z = {15: sign, 14: A, 13: sign * B, 12: C, 11: sign * D}

    def row(i):
        numerator = r * scale ** (24 - i) * Z.get(i, 0)
        denominator = t**9 * b**8
        shifted = numerator // denominator
        assert shifted * denominator == numerator
        return square(i) + shifted

    assert not row(15)
    for i in [14, 13, 12]:
        T[i - 12] = -q * row(i)
        assert not row(i)
    # Rebuild the inverse from the mean X^16 at this scale.
    d, f = T[10], T[9]
    a, w = -d, -f
    mu = -a * d
    g = -a * f - w * d
    assert g == T[7]
    H6 = -w * f - d * mu
    H5 = -a * g - f * mu
    H3 = -g * mu - a * H5 - w * H6
    D, E, F = -2 * a, -2 * w, 6 * a * w
    p = T[6] - H6 - T[8] * D
    v = T[5] - H5 - T[8] * E
    h = T[3] - H3 - T[8] * F
    k = h + 3 * w * p + 3 * a * v
    o = row(8)
    U6, U5, U3 = [row(i) - o * coef for i, coef in zip([6, 5, 3], [D, E, F])]
    full = [row(i) for i in [11, 10, 9, 7]]
    full.extend(
        [
            2 * v * U6 - o * k,
            p * U5 - v * U6,
            p * U3 - h * U6 if mode == "s" else v * U3 - h * U5,
        ]
    )
    got, guards = eqs(coords, par, mode, half=q)
    factors = [b, 1, b, b, b, b, b if mode == "s" else b * b]
    assert full == [x * y for x, y in zip(factors, got)]
    assert [b * b, p, v, r, k, t * r] == [
        guards[0],
        guards[1],
        b * guards[2],
        guards[3],
        b * guards[4],
        guards[7],
    ]
    m = 2 * p * v
    A0, B0, C0 = m * D + k * p, m * E + k * v, m * F + k * h

    def pivot(i, j):
        return m * C0 - A0 * j - B0 * i + 2 * i * j

    assert pivot(m * d - A0, m * f - B0) == b**2 * p * v * guards[5]
    assert pivot(m * a, m * w) == b**2 * p * v * guards[6]


def execute(tape, args, half):
    values = list(args)
    for op, i, j in tape[11:]:
        if op == 0:
            u = i * half
        elif op == -1:
            u = -values[i]
        elif op == 1:
            u = values[i] + values[j]
        else:
            assert op == 2
            u = values[i] * values[j]
        values.append(u)
    return values


def identity():
    for mode in ("v", "s"):
        l, out, n = graph(mode)
        assert len(l) <= 900 and len(out) == 64
        assert max(out[:15]) < n
        assert all(
            op == 0 or (0 <= a < i and 0 <= b < i)
            for i, (op, a, b) in enumerate(l)
            if i >= 11
        )
        ring = Ring.get(["G", "J", "U", "V", "Y", "L", "t", "A", "B", "C", "D"])
        args = list(ring.gens())
        vs = execute(l, args, Q(1, 2))
        F, G = eqs(args[:7], args[7:], mode, Q(1, 2))
        assert [vs[j] for j in out] == F + G + [
            v.derivative(i) for v in F for i in range(7)
        ]
        for sign in (-1, 1):
            angular(sign, mode)
    print(
        "Two signed changes of variables in each chart, rows, guards and all derivative nodes checked.",
        flush=True,
    )


def library(path):
    fn = ct.CDLL(str(Path(path).resolve(strict=True))).test
    ptr = ct.c_void_p
    fn.argtypes = [ct.c_int] * 6 + [ptr] * 5 + [ct.c_int, ptr]
    fn.restype = ct.c_int
    return fn


@lru_cache(None)
def arguments(mode):
    l, o, head = graph(mode)
    return (
        len(l),
        head,
        (ct.c_int * (3 * len(l)))(*(a for v in l for a in v)),
        (ct.c_int * 64)(*o),
    )


def proposal(z, par, mode):
    # This calculation is only a source of candidates for exact dyadic polynomials.
    l, out, _head = graph(mode)
    z = [arb(x) for x in z]
    p = [arb(x) / GRID for x in par]
    for k in range(3):
        v = execute(l, z + p, arb("0.5"))
        inv = arb_mat(7, 7, [v[i] for i in out[15:]]).inv().mid()
        if k < 2:
            dx = inv * arb_mat(7, 1, [v[i] for i in out[:7]])
            z = [(a - b).mid() for a, b in zip(z, dx.entries(), strict=True)]
    return (ct.c_double * 7)(*map(float, z)), (ct.c_double * 49)(
        *map(float, inv.entries())
    )


def case(fn, line):
    face, ctr, half, mode, n, m, extra, seed = line
    axes = [k for k in range(4) if k != abs(face) - 1]
    c = [0] * 4
    c[abs(face) - 1] = GRID * (1 if face > 0 else -1)
    data = [0] * 16
    for i, k in enumerate(axes):
        c[k] = ctr[i]
        data[4 * k + i + 1] = 256 * half[i]
    data[::4] = [256 * t for t in c]
    assert max(map(abs, data)) <= 2**24
    zz, inv = proposal(seed, c, mode)
    table = (ct.c_int * 16)(*data)
    info = (ct.c_double * 4)()
    rc = fn(
        n + extra,
        n,
        m,
        3,
        *arguments(mode),
        table,
        zz,
        inv,
        1 if mode == "s" else 2,
        info,
    )
    return rc, info[0], info[2]


def covering(rows):
    # Prove an exact binary partition. Every common face is included.
    def cut(boxes, domain):
        assert boxes
        if len(boxes) == 1:
            assert boxes[0] == domain
            return
        for i, (a, b) in enumerate(domain):
            if (a + b) % 2:
                continue
            c = (a + b) // 2
            lower = [t for t in boxes if t[i][1] <= c]
            upper = [t for t in boxes if t[i][0] >= c]
            if lower and upper and len(lower) + len(upper) == len(boxes):
                cut(lower, domain[:i] + ((a, c),) + domain[i + 1 :])
                cut(upper, domain[:i] + ((c, b),) + domain[i + 1 :])
                return
        raise AssertionError(domain)

    boxes = [
        tuple((a - b, a + b) for a, b in zip(v[1], v[2], strict=True)) for v in rows
    ]
    cut(boxes, ((-GRID, GRID),) * 3)


def load_cells(file):
    rows = []
    for raw in Path(file).read_text(encoding="ascii").splitlines():
        vals = raw.split()
        assert len(vals) == 18
        face, *dims = map(int, vals[:7])
        ctr, half = dims[:3], dims[3:]
        md = vals[7]
        n, m, k = map(int, vals[8:11])
        assert md in ("s", "v") and 1 <= abs(face) <= 4 and 1 <= m <= n <= n + k <= 14
        assert min(half) > 0 and all(
            abs(a) + b <= GRID for a, b in zip(ctr, half, strict=True)
        )
        rows.append((face, ctr, half, md, n, m, k, vals[-7:]))
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("library")
    parser.add_argument("--data", default=HERE / "tail-four.txt")
    args = parser.parse_args()
    identity()
    fn = library(args.library)
    cells = load_cells(args.data)
    for i, sign in product(range(1, 5), (-1, 1)):
        rows = [v for v in cells if v[0] == sign * i]
        covering(rows)
        rad = contraction = 0.0
        for v in rows:
            rc, r, q = case(fn, v)
            assert rc == 2, (rc, v, r, q)
            rad = max(rad, r)
            contraction = max(contraction, q)
        print(
            sign * i,
            len(rows),
            "passed; diagnostic radius and contraction maxima",
            rad,
            contraction,
            flush=True,
        )
    print("Verified every cell and every guard.", len(cells))
