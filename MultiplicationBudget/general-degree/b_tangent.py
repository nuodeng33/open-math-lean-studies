"""Quadratic Taylor bounds retaining signed dependence on each product tail."""

from flint import arb, arb_poly
from flint import arb_mat as Mat

from b_cone import system


def norm(m):
    return sum(abs(t) for t in m.entries())


class Model:
    """Constant, linear, symmetric quadratic, and a linear combination of tails."""

    def __init__(self, v, g, b=None, k=None):
        self.v = v
        self.g = g
        n = g.ncols()
        self.b = Mat(n, n) if b is None else b
        self.k = k if k is not None else {}
        self.cached = None

    def amounts(self):
        if self.cached is None:
            self.cached = (
                norm(self.g),
                norm(self.b) + sum(abs(c) for c in self.k.values()),
            )
        return self.cached

    def __neg__(x):
        return Model(-x.v, -x.g, -x.b, {j: -c for j, c in x.k.items()})

    def __add__(x, y):
        if not isinstance(y, Model):
            return Model(x.v + y, x.g, x.b, x.k)
        k = x.k.copy()
        for j, c in y.k.items():
            k[j] = k.get(j, 0) + c
        return Model(x.v + y.v, x.g + y.g, x.b + y.b, k)

    __radd__ = __add__

    def __sub__(x, y):
        return x + (-y)

    def __rsub__(x, y):
        return -x + y

    def __mul__(x, y):
        if not isinstance(y, Model):
            return Model(x.v * y, x.g * y, x.b * y, {j: c * y for j, c in x.k.items()})
        k = {j: c * y.v for j, c in x.k.items()}
        for j, c in y.k.items():
            k[j] = k.get(j, 0) + x.v * c
        # An individual remainder is known up to an independent unit interval.
        a, b = x.amounts()
        c, d = y.amounts()
        k[object()] = arb(a * d + b * c + b * d).upper()
        m = x.g.transpose() * y.g
        return Model(
            x.v * y.v,
            x.v * y.g + y.v * x.g,
            x.v * y.b + y.v * x.b + (m + m.transpose()) * arb("0.5"),
            k,
        )

    __rmul__ = __mul__


def raw(z, sg):
    def rat(a, b):
        return arb(a) / b

    if sg == 0:
        return system(z[:11] + [z[12]], z[13:37] + [z[11], z[37]], rat=rat)
    s = z[11]
    return system(
        z[:11] + [s * z[12]], [s * s * z[13], z[14], sg * s * s] + z[15:], rat=rat
    )


def verify(rec, sg, p, eps, equation=raw):
    x = [arb(i) / 10**18 for i in rec["x"]]
    w = [arb(i) / 10**19 for i in rec["w"]]
    T = (
        Mat(12, 12, rec["W"]) * (arb(1) / 10**14)
        if rec["W"]
        else Mat([[int(i == j) for j in range(12)] for i in range(12)])
    )
    assert len(x) == len(w) == 12 and all(e > 0 for e in w) and 0 not in T.det()
    assert len(p) == len(eps) == 26
    assert all(e > 0 for e in eps)
    z = x + p
    J = []
    for k in range(38):
        u = [arb_poly([a, int(i == k)]) for i, a in enumerate(z)]
        J.append([v[1] for v in equation(u, sg)])
    J0 = Mat(J[:12]).transpose()
    B = (J0 * T).inv().mid()
    assert 0 not in B.det()
    L = -(T * B * Mat(J[12:]).transpose()).mid()
    V = Mat(38, 38)
    for i in range(12):
        for j in range(12):
            V[i, j] = T[i, j] * w[j]
        for j in range(26):
            V[i, j + 12] = L[i, j] * eps[j]
    for j in range(26):
        V[12 + j, 12 + j] = eps[j]
    z = [Model(a, Mat([row])) for a, row in zip(z, V.tolist(), strict=True)]
    f = equation(z, sg)
    r = []
    for i in range(12):
        row = Mat(1, 38)
        row[0, i] = w[i]
        g = Model(arb(0), row)
        for j in range(12):
            g = g - f[j] * B[i, j]
        a, b = g.amounts()
        r.append((abs(g.v) + a + b) / w[i])
    rad = norm(z[11].g)
    y = x[11] + arb(0, rad)
    ratio = max(t.upper() for t in r)
    return y, ratio
