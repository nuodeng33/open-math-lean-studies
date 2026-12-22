"""Independent reverse accumulation of signed multiplication remainders.
Run this file with a path to caps-50.json as its only argument.
Python 3.10 and python-flint are required.
"""

import json
import sys
from fractions import Fraction as Q
from math import comb
from typing import ClassVar

from flint import arb, arb_poly, ctx
from flint import arb_mat as Mat

slots = sorted(set(range(3, 29)) - {4, 27}, reverse=True)
weights = [(16 if not j % 2 else 14) - j // 2 for j in slots]


def equations(x, y, swap=False, half=Q(1, 2), third=Q(1, 3)):
    g, r6, n4, n2, n0, lam, s, q, v, r5, n1, xi = x
    if swap:
        tau = xi
        xi = y[0]
        y = y[1:]
    else:
        tau = y[-2]
    kappa = y[-1]

    def cv(ee, ff, i):
        return sum(ee[r] * ff[i - r] for r in range(len(ee)) if 0 <= i - r < len(ff))

    def product(A, B, n):
        p = n // 2
        a, b = A[::2], A[1::2]
        c, d = B[::2], B[1::2]
        if n % 2:
            return cv(a, d, p) + cv(b, c, p)
        return cv(a, c, p) + tau * cv(b, d, p - 1) + kappa * cv(b, d, p)

    def add(A, B, t):
        for i in range(len(B)):
            A[i] += B[i] * t

    Y = [0] * 33
    Y[32] = Y[29] = 1
    Y[27] = xi
    for j, k in zip(slots, y):
        Y[j] = k
    d = -3 * half
    e = (1 - 3 * v) * half
    z = v + xi * third - e
    h = z - e - v * d + 2 * d * e
    H = [0, 0, 0, z, 0, v, 1, 0, 1]
    L = [0, e, d, 0, 1]
    T = [product(H, L, i) for i in range(13)]
    gh = g - T[8]
    A = r6 - T[6] - gh
    B = r5 - T[5] - v * gh
    add(T, [0, 0] + L, A)
    add(T, [product(L, [0, 1], i) for i in range(6)], B)
    T[3] -= lam * h
    G = T.copy()
    add(G, H, gh)
    G[0], G[1], G[2], G[4] = n0, n1, n2, n4
    F = [0] * 21
    for i in range(32, 12, -1):
        F[i - 12] = Y[i] - product(F, G, i)
    W = [Y[i] - product(F, G, i) for i in range(13)]
    a = W[12]
    c = W[8] - a * T[8]
    out = [
        W[i] - a * T[i] - (c * H[i] if i <= 8 else 0) for i in (11, 10, 9, 7, 6, 5, 3)
    ]
    J = T.copy()
    D = H.copy()
    add(J, L, q)
    add(D, L, s)
    w = wh = 0

    def residual(i):
        r = F[i] - product(J, D, i)
        if i <= 12:
            r -= w * T[i]
        if i <= 8:
            r -= wh * H[i]
        return r

    add(J, H, residual(16))
    D[2] += residual(14)
    D[1] += residual(13)
    w = residual(12)
    J[2] += residual(10)
    J[1] += residual(9)
    wh = residual(8)
    return out + [residual(k) for k in (11, 7, 6, 5, 3)]


def evaluate(z, sign):
    s = z[11]
    if sign:
        return equations(
            z[:11] + [s * z[12]],
            [s * s * z[13], z[14], sign * s * s] + z[15:],
            False,
            arb(1) / 2,
            arb(1) / 3,
        )
    return equations(z[:12], z[12:], True, arb(1) / 2, arb(1) / 3)


def norm(v):
    return sum(abs(t) for t in v.entries())


class Reverse:
    # The tape records center-point partials and a single positive local
    # defect for each operation. A multiplication creates the new defect.
    # It may have many paths to the output, so take absolute values only
    # after accumulating the complete reverse derivative to its node.
    tape: ClassVar[list] = []

    def __init__(self, c, a, h=None, parents=(), error=0):
        self.id = len(self.tape)
        self.tape.append((parents, error))
        self.c = c
        self.a = a
        self.h = Mat(38, 38) if h is None else h
        self.cached = None

    def error(self):
        accum = {self.id: arb(1)}
        ans = arb(0)
        for i in range(self.id, -1, -1):
            if i not in accum:
                continue
            parents, error = self.tape[i]
            t = accum.pop(i)
            if error:
                ans += abs(t) * error
            for j, d in parents:
                accum[j] = accum.get(j, 0) + t * d
        return ans

    def bounds(self):
        if self.cached is None:
            self.cached = norm(self.a), norm(self.h) / 2 + self.error()
        return self.cached

    def __add__(x, y):
        if not isinstance(y, Reverse):
            return Reverse(x.c + y, x.a, x.h, [(x.id, 1)])
        return Reverse(x.c + y.c, x.a + y.a, x.h + y.h, [(x.id, 1), (y.id, 1)])

    __radd__ = __add__

    def __neg__(x):
        return Reverse(-x.c, -x.a, -x.h, [(x.id, -1)])

    def __sub__(x, y):
        return x + (-y)

    def __rsub__(x, y):
        return -x + y

    def __mul__(x, y):
        if not isinstance(y, Reverse):
            return Reverse(x.c * y, x.a * y, x.h * y, [(x.id, y)])
        ax, bx = x.bounds()
        ay, by = y.bounds()
        e = ax * by + ay * bx + bx * by
        z = x.a.transpose() * y.a
        h = x.c * y.h + y.c * x.h + z + z.transpose()
        return Reverse(
            x.c * y.c, x.c * y.a + y.c * x.a, h, [(x.id, y.c), (y.id, x.c)], e.upper()
        )

    __rmul__ = __mul__


def ball(x):
    return arb(x.numerator) / x.denominator


def verify(rec, sign, cent, rad):
    center = [arb(x) / 10**18 for x in rec["x"]] + list(map(ball, cent))
    r = [arb(x) / 10**19 for x in rec["w"]]
    eps = list(map(ball, rad))
    assert (
        len(r) == 12
        and len(eps) == 26
        and len(center) == 38
        and all(t > 0 for t in r + eps)
    )
    S = (
        Mat(12, 12, rec["W"]) * (arb(1) / 10**14)
        if rec["W"]
        else Mat([[int(j == k) for k in range(12)] for j in range(12)])
    )
    assert 0 not in S.det()
    J = []
    for k in range(38):
        vals = [arb_poly([v, int(i == k)]) for i, v in enumerate(center)]
        J.append([v[1] for v in evaluate(vals, sign)])
    B = (Mat(J[:12]).transpose() * S).inv().mid()
    assert 0 not in B.det()
    L = -(S * B * Mat(J[12:]).transpose()).mid()
    Reverse.tape = []
    # Order the 26 external directions first and 12 residuals last.
    a = [
        Reverse(
            center[i],
            Mat(
                [
                    [L[i, j] * eps[j] for j in range(26)]
                    + [S[i, j] * r[j] for j in range(12)]
                ]
            ),
        )
        for i in range(12)
    ]
    for i in range(26):
        v = Mat(1, 38)
        v[0, i] = eps[i]
        a.append(Reverse(center[i + 12], v))
    Y = evaluate(a, sign)
    maxratio = 0
    for i in range(12):
        v = Mat(1, 38)
        v[0, 26 + i] = r[i]
        w = Reverse(arb(0), v)
        for j in range(12):
            w -= Y[j] * B[i, j]
        q = (abs(w.c) + norm(w.a) + norm(w.h) / 2 + w.error()) / r[i]
        assert q < 1, q
        maxratio = max(maxratio, q.upper())
    low = center[11] - norm(a[11].a)
    high = center[11] + norm(a[11].a)
    scale = arb(rec["T"]) / 10**9
    if sign:
        assert low > 0 and high < scale
    else:
        assert low > -(scale**3) and high < -((arb(rec["Tlo"]) / 10**9) ** 3)
    return maxratio


D = Q(68, 5)
N = 50
C = 57
U = Q(C, 9)
PI = Q(21, 250)


def envelopes(q):
    # Re-expand the two or three eliminated high monomials first, then
    # take absolute values of the combined coefficients separately.
    b = D / 16
    out = []
    for j in slots:
        i = j // 2
        if j % 2 == 0:
            top = comb(16, i) * (-b) ** (16 - i) + 16 * b * comb(15, i) * (-b) ** (
                15 - i
            )
            val = abs(top) + sum(
                comb(m, i) * b ** (m - i) * D ** (16 - m) for m in range(i, 15)
            )
        elif i == 12:
            val = q
        else:
            top = (
                comb(14, i) * (-b) ** (14 - i)
                + 14 * b * comb(13, i) * (-b) ** (13 - i)
                + 91 * b * b * comb(12, i) * (-b) ** (12 - i)
            )
            om = comb(13, i) * (-b) ** (13 - i) + 13 * b * comb(12, i) * (-b) ** (
                12 - i
            )
            val = abs(top) + U * abs(om) + q * comb(12, i) * b ** (12 - i)
            val += sum(
                N * comb(m, i) * b ** (m - i) * D ** (14 - m) for m in range(i, 12)
            )
        out.append(val)
    return out


def run(path):
    ctx.prec = 206
    with open(path, encoding="ascii") as f:
        tau, side = json.load(f)
    assert D**3 >= N**2
    H = envelopes(C * C)
    assert len(H) == 24 and all(s <= C**r for s, r in zip(H, weights))
    assert H[0] <= PI * C**2
    end = -C * C
    for lo, hi, rec in tau:
        assert lo == end and hi > lo
        end = hi
        a = Q(rec["Tlo"], 10**9)
        b = Q(rec["T"], 10**9)
        assert 0 < a < b
        mid = [Q(0)] * 26
        mid[3] = Q(rec["q0"], 10**15)
        bound = envelopes(max(abs(lo), abs(hi)))
        rad = [U * b] + [s * b**r for s, r in zip(bound, weights)] + [D * b**4 / 16]
        rad[3] = max(abs(mid[3] - x * v * v) for x in (lo, hi) for v in (a, b))
        print("tau", lo, hi, verify(rec, 0, mid, rad).str(12), flush=True)
    assert end == C * C
    covered = set()
    for sg, a, b, c, d, rec in side:
        assert sg in (-1, 1) and 0 <= a < b <= 256 and -256 <= c < d <= 256
        for i in range(a, b):
            for j in range(c, d):
                covered.add((sg, i, j))
        t = Q(rec["T"], 10**9) / C
        assert t > 0
        mid = [Q(a + b, 512 * 9), PI * Q(c + d, 512)] + [Q(0)] * 24
        rad = [Q(b - a, 512 * 9), PI * Q(d - c, 512)]
        rad += [s * t**r for j, s, r in zip(slots, H, weights) if j not in (28, 25)]
        rad += [t**3, D * t**4 / 16]
        print("side", sg, a, b, c, d, verify(rec, sg, mid, rad).str(12), flush=True)
    assert len(covered) == 2 * 256 * 512
    n = sum(32 - j for j in range(31) if j not in (0, 1, 2, 4, 25, 27, 29))
    assert n == 391
    missed = Q(C, 9 * N) * Q(C * C, N * N) * Q(n, n + 15) / (2 * N * N)
    assert missed < Q(3171, 100000000)
    print("uncovered <=", missed, "PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    run(sys.argv[1])
