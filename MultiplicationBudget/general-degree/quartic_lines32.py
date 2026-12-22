"""Interval certificates for two full z-lines on the nilpotent quartic B chart."""

import json
from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx

if not __debug__:
    raise RuntimeError("Enable assertions.")

ctx.prec = 160


def Bsys(x, inputs):
    a, b, c, d, e, i, j, k, l, m, n, v, w, g, r = x
    pa, ma, ww, uu, vv, zz = inputs
    q = a + d * arb("0.5")
    P = [
        [c, b, a, 1],
        [i, j, -k * arb("0.5")],
        [l, m, -n * arb("0.5")],
        [r, g - 3 * k * n],
    ]
    D = [[e, d, 1], [v, k], [w, n], [g]]
    Y = [[0] * 8 + [1], [0], [0], [zz, vv, uu, ww, ma, pa, 3]]

    def coeff(A, i, j):
        if i < 0 or j < 0 or i >= len(A) or j >= len(A[i]):
            return 0
        return A[i][j]

    def quotient(Y, D, b):
        Q = [[0] * (b + 1) for _ in range(4)]
        R = [[0] * (len(D[0]) - 1) for _ in range(4)]
        top = len(D[0]) - 1
        for i in range(4):
            for j0 in range(b + top, -1, -1):
                u = coeff(Y, i, j0) - sum(
                    aa * coeff(Q, i - z, j0 - j)
                    for z in range(i + 1)
                    for j, aa in enumerate(D[z])
                    if (z, j) != (0, top)
                )
                if j0 >= top:
                    Q[i][j0 - top] = u
                else:
                    R[i][j0] = u
        return Q, R

    Q, R = quotient(Y, P, 5)
    W, V = quotient(Q, D, 3)
    be = R[0][2]
    fs = []
    for i0 in [1, 2]:
        fs.extend(
            (
                W[i0][1] - P[i0][1] + 2 * q * D[i0][1],
                V[i0][1],
                R[i0][2],
                R[i0][1] - be * D[i0][1],
            )
        )
    fs.extend(
        (
            W[3][1] - P[3][1],
            W[3][0] - P[3][0] + 2 * q * g,
            V[3][1],
            V[3][0],
            R[3][2],
            R[3][1],
            R[3][0] - be * g,
        )
    )

    return fs


class Dom:
    def __init__(self, poly):
        self.p = poly

    def __add__(self, x):
        return Dom(self.p + (x.p if isinstance(x, Dom) else abs(x)))

    __radd__ = __sub__ = __rsub__ = __add__

    def __neg__(self):
        return self

    def __mul__(self, x):
        return Dom(self.p * (x.p if isinstance(x, Dom) else abs(x)))

    __rmul__ = __mul__


def hess(x, y, r):
    xx = [Dom(arb_poly([size(v) + r, 1])) for v in x]
    yy = [Dom(arb_poly([size(v)])) for v in y]
    return 2 * max(a.p[2].upper() for a in Bsys(xx, yy))


class Jet:
    def __init__(self, p, g=None):
        self.p = p
        self.g = g if g is not None else [0] * 15

    def __mul__(self, z):
        p = self.p
        if not isinstance(z, Jet):
            return Jet(p * z, [x * z for x in self.g])
        return Jet(p * z.p, [u * z.p + v * p for u, v in zip(self.g, z.g)])

    __rmul__ = __mul__

    def __neg__(self):
        return Jet(-self.p, [-x for x in self.g])

    def __add__(self, z):
        if not isinstance(z, Jet):
            return Jet(self.p + z, self.g)
        return Jet(self.p + z.p, [u + v for u, v in zip(self.g, z.g)])

    __radd__ = __add__

    def __sub__(self, z):
        return self + (-z)

    def __rsub__(self, z):
        return z + (-self)


def first(x, y):
    args = [Jet(v, [int(i == j) for i in range(15)]) for j, v in enumerate(x)]
    res = Bsys(args, [Jet(v) for v in y])
    return [a.p for a in res], [a.g for a in res]


def jac(x, y):
    f, J = first(x, y)
    return arb_mat([[v] for v in f]), arb_mat(J)


def refine(x, y):
    x = [arb(v) for v in x]
    for k in range(4):
        f, J = jac(x, y)
        err = J.inv() * f
        x = [(u - v).mid() for u, v in zip(x, err.entries())]
    return x


def norm(m):
    return max(sum(abs(d) for d in row).upper() for row in m.tolist())


def size(pol):
    return sum(abs(val) for val in pol.coeffs())


def tube(x, y, N=18, K=5):
    x0 = refine(x, [f[0] for f in y])
    f0, J0 = jac(x0, [f[0] for f in y])
    B = J0.inv().mid()
    assert norm(B * f0) < arb("1e-25")
    r = arb(2) ** -36
    xp = [arb_poly([t]) for t in x0]
    for k in range(1, N + 1):
        yk = Bsys(xp, y)
        r0 = (B * arb_mat([[p[k]] for p in yk])).entries()
        for z1, y1 in zip(xp, r0):
            z1[k] = -y1.mid()
    f, G = first(xp, y)
    dl = max(max(len(r1) if isinstance(r1, arb_poly) else 1 for r1 in row) for row in G)
    J = [
        arb_mat(
            [
                [
                    (r1[k] if isinstance(r1, arb_poly) else r1 * int(k == 0))
                    for r1 in row
                ]
                for row in G
            ]
        )
        for k in range(dl)
    ]
    Bs = [B]
    for k in range(1, K + 1):
        y1 = arb_mat(15, 15)
        for i in range(1, min(len(J), k + 1)):
            y1 += Bs[k - i] * J[i]
        Bs.append(-(y1 * B).mid())
    Bnorm = sum(norm(v) for v in Bs)
    I = arb_mat([[int(i == j) for i in range(15)] for j in range(15)])
    n0 = arb(0)
    for k in range(len(J) + K):
        z0 = I if k == 0 else arb_mat(15, 15)
        for j in range(min(k, K) + 1):
            if k - j < len(J):
                z0 = z0 - Bs[j] * J[k - j]
        n0 += norm(z0)
    # Radius for the entire poly line
    X = [v[0] + arb(0, size(v - v[0]) + r) for v in xp]
    gm = 1 + 10 * xp[7] * xp[10]
    guard = gm[0] + arb(0, size(gm - gm[0]) + 10 * r * (abs(X[7]) + abs(X[10]) + r))
    second = hess(xp, y, r) * Bnorm * r
    eps = Bnorm * max(size(v).upper() for v in f)
    score = n0 + second + eps / r
    assert score < 1 and 0 not in X[7] and 0 not in guard
    return score.upper(), abs(X[7]).lower(), abs(guard).lower()


def line(mode, sgn, center, width, u=0, v=1):
    h = arb_poly([arb(center), arb(width)])
    a = 1 + 0 * h if mode == 0 else h
    zz = sgn * h if mode == 0 else sgn + 0 * h
    return [
        a * arb("0.1"),
        a * a,
        -(a**3) * arb("0.001"),
        u * a**4 * arb("0.0001"),
        -v * a**5 * arb("0.00001"),
        zz,
    ]


def run():
    data = json.loads(
        Path(__file__).with_name("quartic-lines32.json").read_text(encoding="ascii")
    )
    scale = 2**16
    count = 0
    for u, v in [(0, 1), (51, 50)]:
        for mode, sgn, endpoint in [
            (0, 1, scale),
            (0, -1, scale // 8),
            (1, 1, scale),
            (1, -1, 3 * scale // 2),
        ]:
            start = 0
            bounds = []
            for a, b, c, d, l, r, x in data:
                if (a, b, c, d) != (mode, sgn, u, v):
                    continue
                assert l == start and l < r and len(x) == 15
                start = r
                y = line(
                    mode, sgn, arb(r + l) / (2 * scale), arb(r - l) / (2 * scale), u, v
                )
                result = tube([arb(i) / 10**14 for i in x], y)
                bounds.append(result)
                count += 1
            assert start == endpoint
            print(
                (u, v),
                mode,
                sgn,
                len(bounds),
                "max norm",
                max(item[0] for item in bounds).str(6),
                "min |k|",
                min(item[1] for item in bounds).str(6),
                "min |guard|",
                min(item[2] for item in bounds).str(6),
                flush=True,
            )
    assert count == len(data) and 3**6 > 8 * 2**6
    print(count, "intervals on two complete lines passed.")


if __name__ == "__main__":
    run()
