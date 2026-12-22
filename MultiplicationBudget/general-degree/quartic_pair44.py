"""Two leading variable coefficients on the quartic limit at degree 44."""

import json
from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx

from quartic_axis44 import features, rows

ctx.prec = 140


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
    return 2 * max(a.p[2].upper() for a in rows(xx, yy))


class Jet:
    def __init__(self, p, g=None):
        self.p = p
        self.g = g if g is not None else [0] * 39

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
    args = [Jet(v, [int(i == j) for i in range(39)]) for j, v in enumerate(x)]
    res = rows(args, [Jet(v) for v in y])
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


def tube(x, y, N=16, K=6):
    x0 = refine(x, [f[0] for f in y])
    f0, J0 = jac(x0, [f[0] for f in y])
    B = J0.inv().mid()
    assert norm(B * f0) < arb("1e-25")
    r = arb(2) ** -39
    xp = [arb_poly([t]) for t in x0]
    for k in range(1, N + 1):
        yk = rows(xp, y)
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
    Jtail = sum(norm(p) for p in J[16:])
    J = J[:16]
    Bs = [B]
    for k in range(1, K + 1):
        y1 = arb_mat(39, 39)
        for i in range(1, min(len(J), k + 1)):
            y1 += Bs[k - i] * J[i]
        Bs.append(-(y1 * B).mid())
    Bnorm = sum(norm(v) for v in Bs)
    I = arb_mat([[int(i == j) for i in range(39)] for j in range(39)])
    n0 = arb(0)
    for k in range(len(J) + K):
        z0 = I if k == 0 else arb_mat(39, 39)
        for j in range(min(k, K) + 1):
            if k - j < len(J):
                z0 = z0 - Bs[j] * J[k - j]
        n0 += norm(z0)
    # Radius for the entire poly line
    X = [v[0] + arb(0, size(v - v[0]) + r) for v in xp]
    de, a, b, g = features(X)
    second = hess(xp, y, r) * Bnorm * r
    eps = Bnorm * max(size(v).upper() for v in f)
    score = n0 + second + eps / r + Bnorm * Jtail
    good = (
        score < 1 and 0 not in X[0] and 0 not in de and 0 not in g and a > 0 and b > 0
    )

    assert good
    return score.upper()


def face(mode, center, width):
    a = arb_poly([arb(center), arb(width)])
    z = arb_poly([0])
    u = arb_poly([1])
    w = [z] * 39
    w[35] = 4 * u
    w[31], w[27] = [(u, a), (a, u), (a, -u)][mode]
    return w


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    data = json.loads(
        Path(__file__).with_name("quartic-pair44.json").read_text(encoding="ascii")
    )
    grid = 2**18
    total = 0
    for index in range(3):
        last = -grid if index == 0 else 0
        scores = []
        for mode, left, right, x in data:
            if mode != index:
                continue
            assert last == left and left < right and len(x) == 39
            last = right
            w = face(
                mode, arb(left + right) / (2 * grid), arb(right - left) / (2 * grid)
            )
            score = tube([arb(i) / 10**14 for i in x], w)
            scores.append(score)
        assert last == grid
        total += len(scores)
        print(
            index,
            "closed intervals",
            len(scores),
            "max score",
            max(scores).str(7),
            flush=True,
        )
    assert total == len(data)
    print("PASS", total, "intervals")


if __name__ == "__main__":
    run()
