"""Degree 44. Propagate each discarded product to the final test with its sign."""

import json
from functools import lru_cache
from pathlib import Path

from flint import arb, arb_poly, ctx
from flint import arb_mat as Mat

from adjoint_bounds import ETA, RANGES, C, constants, region, transform, window
from seven_cone import equations

N = 74


def ball(x):
    return arb(x.numerator) / x.denominator


def norm(M):
    return sum(abs(x) for x in M.entries())


class Node:
    """Make a common-subexpression graph using rational constants."""

    def __init__(self, i):
        self.i = i

    @staticmethod
    @lru_cache(None)
    def make(op, a, b=0):
        i = len(Node.ops)
        Node.ops.append((op, a, b))
        return Node(i)

    def __add__(x, y):
        if not isinstance(y, Node):
            if not y:
                return x
            y = Node.make("c", y)
        return Node.make("+", min(x.i, y.i), max(x.i, y.i))

    __radd__ = __add__

    def __sub__(x, y):
        if not isinstance(y, Node):
            if not y:
                return x
            y = Node.make("c", y)
        return Node.make("-", x.i, y.i)

    def __rsub__(x, y):
        return Node.make("c", y) - x

    def __mul__(x, y):
        if not isinstance(y, Node):
            if y == 1:
                return x
            if not y:
                return 0
            y = Node.make("c", y)
        return Node.make("*", min(x.i, y.i), max(x.i, y.i))

    __rmul__ = __mul__

    def __neg__(x):
        return x * (-1)


def graph(cube, evaluator=equations):
    Node.make.cache_clear()
    Node.ops = []
    z = [Node.make("x", i) for i in range(75)]
    f, g = evaluator(z[:37], z[37:], cube)
    ends = [j.i for j in [*f, g]]
    ops = Node.ops
    refs = [0] * len(ops)
    for i in ends:
        refs[i] += 1
    count = 0
    for i in range(len(ops) - 1, -1, -1):
        op, a, b = ops[i]
        if not refs[i] or op in "cx":
            continue
        refs[a] += 1
        refs[b] += 1
        if op == "*" and ops[a][0] != "c" and ops[b][0] != "c":
            count += 1
    return ops, refs, count, ends


class Jet:
    """Constant, linear row, symmetric quadratic matrix, signed tail row."""

    def __init__(self, c, a, b, k):
        self.c, self.a, self.b, self.k = c, a, b, k
        self.size = None

    def norms(self, errors):
        if self.size is None:
            tail = sum(abs(u) * e for u, e in zip(self.k.entries(), errors))
            self.size = norm(self.a), norm(self.b) + tail
        return self.size

    def scale(self, s):
        return Jet(self.c * s, self.a * s, self.b * s, self.k * s)

    def add(self, y):
        return Jet(self.c + y.c, self.a + y.a, self.b + y.b, self.k + y.k)

    def mul(x, y, errors):
        ax, bx = x.norms(errors)
        ay, by = y.norms(errors)
        k = x.k * y.c + y.k * x.c
        j = len(errors)
        assert k[0, j] == 0
        k[0, j] = 1
        errors.append(ax * by + ay * bx + bx * by)
        q = x.a.transpose() * y.a
        b = x.b * y.c + y.b * x.c + (q + q.transpose()) * arb("0.5")
        return Jet(x.c * y.c, x.a * y.c + y.a * x.c, b, k)


def run_graph(cube, center, affine, evaluator=equations):
    ops, refs, count, ends = graph(cube, evaluator)
    rows = affine.tolist()
    val = [None] * len(ops)
    errors = []
    zeros = Mat(N, N), Mat(1, count)
    for i, (op, a, b) in enumerate(ops):
        if not refs[i]:
            continue
        if op == "x":
            val[i] = Jet(center[a], Mat([rows[a]]), *zeros)
            continue
        if op == "c":
            val[i] = ball(a)
            continue
        x, y = val[a], val[b]
        if op == "*":
            if isinstance(x, arb):
                z = y.scale(x)
            elif isinstance(y, arb):
                z = x.scale(y)
            else:
                z = x.mul(y, errors)
        else:
            if isinstance(x, arb):
                x = Jet(x, Mat(1, N), *zeros)
            if isinstance(y, arb):
                y = Jet(y, Mat(1, N), *zeros)
            z = x.add(y if op == "+" else y.scale(-1))
        val[i] = z
        for j in (a, b):
            refs[j] -= 1
            if refs[j] == 0:
                val[j] = None
    assert len(errors) == count
    return [val[i] for i in ends[:-1]], val[ends[-1]], errors


def jac(x, p, cube, evaluator=equations):
    columns = []
    for j in range(75):
        w = [arb_poly([v, int(i == j)]) for i, v in enumerate(x + p)]
        f, _ = evaluator(w[:37], w[37:], cube, lambda a, b: arb(a) / b)
        columns.append([y[1] for y in f])
    return Mat(columns[:37]).transpose(), Mat(columns[37:]).transpose()


def margins(mode, x, p, e, L, T, radius):
    rw = sum(abs(T[5, i]) * radius[i] for i in range(36))
    if mode == 0:
        width = rw + sum(abs(L[5, j]) * e[j] for j in range(38))
        assert x[5] > width
        return [ball(ETA / C) - x[5] - width]
    ans = []
    for i, s in enumerate(region(mode)[2]):
        h, d, _ = window(mode, i)
        z = x[5] - ball(s**3) + sum(L[5, j] * (ball(h[j]) - p[j]) for j in range(38))
        ans.append(
            (1 - 2 * i) * z - rw - sum(abs(L[5, j]) * ball(d[j]) for j in range(38))
        )
    return ans


def graph_test(mode, x, theta, rows, radius, B, evaluator=equations):
    kappa = x[21] - sum(abs(t) for t in rows[21])
    assert kappa > 0
    f, g, errors = run_graph(mode, x + theta, Mat(rows), evaluator=evaluator)
    guard = abs(g.c) - sum(g.norms(errors))
    assert guard > 0
    constant = (B * Mat([[z.c] for z in f])).entries()
    linear = B * Mat([z.a.entries() for z in f])
    tail = B * Mat([z.k.entries() for z in f])
    ratios = []
    for i, row in enumerate(tail.tolist()):
        linear[i, i] -= radius[i]
        quad = sum((f[j].b * B[i, j] for j in range(36)), Mat(N, N))
        upper = (
            abs(constant[i])
            + sum(abs(linear[i, j]) for j in range(N))
            + norm(quad)
            + sum(abs(v) * e for v, e in zip(row, errors, strict=True))
        )
        ratios.append(upper / radius[i])
    assert all(v < 1 for v in ratios)
    return kappa, guard, ratios, len(errors)


def verify(mode, data):
    q, d, r = window(mode)
    p, e = list(map(ball, q)), list(map(ball, d))
    F = Mat([[ball(a) for a in row] for row in transform(r)])
    theta = (F * Mat([[v] for v in p])).entries()
    x = [arb(i) / 10**15 for i in data["center"]]
    T = Mat(data["basis"]) * (arb(1) / 10**10)
    radius = [arb(i) / 10**14 for i in data["radius"]]
    assert len(x) == 37 and len(radius) == 36 and all(v > 0 for v in radius)
    J, D = jac(x, theta, bool(mode))
    B = (J * T).inv().mid()
    assert 0 not in B.det()
    L = -(T * B * D * F).mid()
    tests = margins(mode, x, p, e, L, T, radius)
    assert all(v > 0 for v in tests)
    rows = [
        [T[i, j] * radius[j] for j in range(36)] + [L[i, j] * e[j] for j in range(38)]
        for i in range(37)
    ]
    rows += [[arb(0)] * 36 + [F[i, j] * e[j] for j in range(38)] for i in range(38)]
    kappa, guard, ratios, count = graph_test(bool(mode), x, theta, rows, radius, B)
    print(
        "box",
        mode,
        "products",
        count,
        "margins",
        *(v.str(7) for v in tests),
        "kappa",
        kappa.str(7),
        "guard",
        guard.str(7),
        "ratio",
        max(t.upper() for t in ratios).str(8),
        flush=True,
    )


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ctx.prec = 152
    constants()
    data = json.loads(
        Path(__file__).with_name("adjoint-seeds.json").read_text(encoding="ascii")
    )
    assert len(data) == 1 + len(RANGES)
    for i, row in enumerate(data):
        verify(i, row)
    print("PASS")


if __name__ == "__main__":
    main()
