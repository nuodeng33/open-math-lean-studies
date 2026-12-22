"""Independent verification of 25 degree-44 boxes.
No source files from the certificate are imported. Use Python >=3.10 and python-flint.
"""

import json
from fractions import Fraction as F
from math import comb as choose
from pathlib import Path
from typing import ClassVar

from flint import arb as A
from flint import arb_mat as Matrix
from flint import arb_poly as Poly
from flint import ctx

S = sorted(set(range(3, 41)) - {4, 39}, reverse=True)


def weight(j):
    return (41 if j & 1 else 44) // 2 - j // 2


def ball(x):
    return A(x.numerator) / x.denominator


def norm(m):
    return sum(abs(t) for t in m.entries()).upper()


def equations(x, p, kind):
    """Even/odd pair arithmetic. kind=0 for cone, 2 for middle, +/-1 for side."""
    h, b, j, k, v, s = x[:6]
    if kind == 2:
        a, tau = s, 1
        rho, xi = p[:2]
        targets = p[2:]
    else:
        a, (tau, rho) = 1, p[-2:]
        if kind:
            xi = s * p[0]
            targets = [p[1] * s * s, p[2], (s * s) * kind] + p[3:-2]
        else:
            xi, targets = s, p[:-2]
    d = h * (-A(4) / 3)
    e = (a - v * 4) * (A(1) / 3)
    w = (v - e) * h + xi * A("0.25")
    H = ([0, 0, 0, h, 1], [0, w, v])
    T = ([0, 0, 0, b, 0, h + d, 1], [0, k, j, w + e * h + d * v, v + e])
    Z2 = ([0, 0, 1], [])
    Z = ([0, 1], [])
    U = ([], [1])
    one = ([1], [])
    basis = [T, H, Z2, Z, U, one]

    def combine(*terms):
        return tuple(
            [
                sum(row[z][i] * t for t, row in terms if len(row[z]) > i)
                for i in range(max(len(row[z]) for t, row in terms))
            ]
            for z in (0, 1)
        )

    def conv(a, b):
        if not a or not b:
            return []
        return [
            sum(
                a[t] * b[k - t]
                for t in range(max(0, k - len(b) + 1), min(k + 1, len(a)))
            )
            for k in range(len(a) + len(b) - 1)
        ]

    def product(u, v):
        ee = conv(u[0], v[0])
        eo = conv(u[0], v[1])
        oe = conv(u[1], v[0])
        oo = conv(u[1], v[1])
        return combine(
            (1, (ee, eo)), (1, ([], oe)), (rho, (oo, [])), (tau, ([0] + oo, []))
        )

    def form(i, bases):
        return combine(*zip(x[i : i + len(bases)], bases, strict=True))

    M = combine((1, T), (1, form(6, basis[1:5])))
    R = combine((1, H), (1, form(10, basis[2:5])))
    N, K = form(13, basis[1:5]), form(17, basis[1:5])
    B = combine((1, product(M, R)), (-1, product(N, K)))
    A0 = combine(
        (1, product(M, M)),
        (-1, product(N, N)),
        (x[21], combine((1, product(R, R)), (-1, product(K, K)))),
    )
    F0 = combine((1, A0), (x[22], B), (1, form(23, basis)))
    G0 = combine((1, B), (1, form(29, basis)))
    out = combine((1, product(F0, G0)), (x[35], T), (x[36], H))
    return [
        out[i % 2][i // 2] - t for i, t in zip(S, targets, strict=True)
    ], w - h * e - d * v + 2 * d * e


class Jet:
    """Reverse accumulation over a tape with one center derivative per edge."""

    tape: ClassVar[list] = []
    zero_hessian = Matrix(74, 74)

    def __init__(self, v, r, q=None, parents=(), err=None):
        self.index = len(self.tape)
        self.v = v
        self.r = r
        self.q = self.zero_hessian if q is None else q
        self.cached = None
        self.tape.append((parents, err))

    def size(self):
        if self.cached is None:
            d = {self.index: A(1)}
            total = A(0)
            for i in range(self.index, -1, -1):
                if i not in d:
                    continue
                mult = d.pop(i)
                edges, eps = self.tape[i]
                if eps is not None:
                    total += abs(mult) * eps
                for j, z in edges:
                    d[j] = d.get(j, 0) + mult * z
            assert not d
            self.cached = norm(self.r), (total + norm(self.q) / 2).upper()
        return self.cached

    def __add__(u, v):
        if isinstance(v, Jet):
            return Jet(u.v + v.v, u.r + v.r, u.q + v.q, [(u.index, 1), (v.index, 1)])
        if not v:
            return u
        return Jet(u.v + v, u.r, u.q, [(u.index, 1)])

    __radd__ = __add__

    def __neg__(u):
        return u * (-1)

    def __sub__(u, v):
        return u + (-v)

    def __rsub__(u, v):
        return -u + v

    def __mul__(u, v):
        if not isinstance(v, Jet):
            if not v:
                return 0
            if v == 1:
                return u
            return Jet(u.v * v, u.r * v, u.q * v, [(u.index, v)])
        a, b = u.size()
        c, d = v.size()
        eps = (a * d + b * c + b * d).upper()
        w = u.r.transpose() * v.r
        return Jet(
            u.v * v.v,
            u.r * v.v + v.r * u.v,
            u.q * v.v + v.q * u.v + w + w.transpose(),
            [(u.index, v.v), (v.index, u.v)],
            eps,
        )

    __rmul__ = __mul__


def identity(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def verify(rec, kind, p, e, H=None, endpoints=None):
    if H is None:
        H = identity(38)
    T = Matrix([list(map(ball, row)) for row in H])
    assert 0 not in T.det()
    p = list(map(ball, p))
    e = list(map(ball, e))
    proj = abs(kind) == 1
    v = [A(z) / 10 ** (16 if proj else 15) for z in rec["center"]]
    r = [A(z) / 10 ** (16 if proj else 14) for z in rec["radius"]]
    V = Matrix(rec["basis"]) * (A(1) / 10 ** (13 if proj else 10))
    assert (
        len(v) == 37
        and len(r) == 36
        and len(p) == len(e) == 38
        and all(z > 0 for z in r + e)
    )
    assert V.nrows() == 37 and V.ncols() == 36
    theta = (T * Matrix([p]).transpose()).entries()
    cols = []
    for k in range(75):
        arg = [Poly([t, int(i == k)]) for i, t in enumerate(v + theta)]
        col, _ = equations(arg[:37], arg[37:], kind)
        cols.append([z[1] for z in col])
    B = (Matrix(cols[:37]).transpose() * V).inv().mid()
    assert 0 not in B.det()
    L = -(V * B * Matrix(cols[37:]).transpose() * T).mid()
    Jet.tape = []
    x = [
        Jet(
            v[i],
            Matrix(
                [
                    [L[i, j] * e[j] for j in range(38)]
                    + [V[i, j] * r[j] for j in range(36)]
                ]
            ),
        )
        for i in range(37)
    ]
    params = [
        Jet(theta[i], Matrix([[T[i, j] * e[j] for j in range(38)] + [0] * 36]))
        for i in range(38)
    ]
    assert v[21] > norm(x[21].r)
    if kind != 2:
        assert v[5] > norm(x[5].r)
        top = F(rec["max"], 10**9) if proj else F(31, 11230)
        assert v[5] + norm(x[5].r) < ball(top)
    else:
        assert endpoints is not None
        for sign, s, center, width in endpoints:
            mid = v[5] + sum(L[5, j] * (ball(center[j]) - p[j]) for j in range(38))
            span = sum(abs(L[5, j]) * ball(width[j]) for j in range(38))
            span += sum(abs(V[5, j]) * r[j] for j in range(36))
            assert sign * (mid - ball(s**3)) > span
    f, g = equations(x, params, kind)
    assert abs(g.v) > sum(g.size())
    ratios = []
    for i in range(36):
        vec = Matrix(1, 74)
        vec[0, 38 + i] = r[i]
        y = Jet(A(0), vec)
        for j in range(36):
            y -= f[j] * B[i, j]
        ratios.append(((abs(y.v) + sum(y.size())) / r[i]).upper())
    print(
        "kind",
        kind,
        "max ratio",
        max(ratios).str(12),
        "guard",
        (abs(g.v) - sum(g.size())).str(8),
        "kappa",
        (v[21] - norm(x[21].r)).str(8),
        flush=True,
    )
    assert max(ratios) < 1
    return max(ratios)


N, D, C, K, P = F(4, 3), F(303, 250), F(41, 20), F(1123, 100), F(517, 1000)
b = C / K


def projected_bound(j):
    i = j // 2
    m = weight(j)
    d = D / 22
    if j % 2 == 0:
        a = choose(22, i) * (-d) ** m + 22 * d * choose(21, i) * (-d) ** (m - 1)
        return abs(a) + sum(
            choose(l, i) * d ** (l - i) * D ** (22 - l) for l in range(i, 21)
        )
    a = (
        choose(20, i) * (-d) ** m
        + 20 * d * choose(19, i) * (-d) ** (m - 1)
        + 190 * d**2 * choose(18, i) * (-d) ** (m - 2)
    )
    o = choose(19, i) * (-d) ** (m - 1) + 19 * d * choose(18, i) * (-d) ** (m - 2)
    return (
        abs(a)
        + b * abs(o)
        + C * C * choose(18, i) * d ** (m - 2)
        + sum(N * D ** (20 - l) * choose(l, i) * d ** (l - i) for l in range(i, 18))
    )


def projected(rec):
    lo, hi = rec["a"]
    left, right = rec["p"]
    sign = rec["q_sign"]
    eps = rec["om_sign"]
    assert sign in (-1, 1) and eps in (-1, 1)
    assert 0 <= lo < hi <= 256 and -256 <= left < right <= 256
    u = F(rec["max"], 10**9) / C
    p = [F(lo + hi, 512) * eps / K, F(left + right, 512) * P] + [F(0)] * 36
    e = (
        [F(hi - lo, 512) / K, F(right - left, 512) * P]
        + [projected_bound(j) * u ** weight(j) for j in S if j not in (37, 40)]
        + [u**3, D * u**4 / 22]
    )
    return verify(rec, sign, p, e)


def run_sides(path):
    assert D**3 > N**2
    assert projected_bound(40) <= P * C**2
    assert all(projected_bound(i) <= C ** weight(i) for i in S)
    assert D / 22 < C**4 and 1 < C**3
    assert (
        (C**2 + 19 * b * D / 22 + 190 * (D / 22) ** 2) ** 3 < 2**7
        and b <= F(23, 100)
        and N < 2
    )
    sides = json.loads((path / "seven-three-seeds.json").read_text())
    covered = {-1: set(), 1: set()}
    for i, rec in enumerate(sides):
        print("side", i, end=" ", flush=True)
        projected(rec)
        covered[rec["q_sign"]].update(
            (x, y) for x in range(*rec["a"]) for y in range(*rec["p"])
        )
    assert all(len(c) == 256 * 512 for c in covered.values())
    print("ALL SIDES PASS", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    ctx.prec = 212
    run_sides(Path(__file__).resolve().parent)
