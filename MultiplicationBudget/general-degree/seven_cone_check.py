"""Seven real products at degree 44, closed-box certificates for both cones."""

import json
from pathlib import Path

from flint import arb, arb_poly, ctx
from flint import arb_mat as Mat

from seven_bounds import ETA, C, box_data, estimates
from seven_cone import check, equations

N = 74


def norm(a):
    return sum(abs(x) for x in a.entries())


class Jet:
    """c + u p + p^t b p, with absolute remainder r on the unit cube."""

    def __init__(self, c, u, b=None, r=0):
        self.c = c
        self.u = u
        self.b = b if b is not None else Mat(N, N)
        self.r = r
        self.saved = None

    def norms(self):
        if self.saved is None:
            self.saved = norm(self.u), norm(self.b)
        return self.saved

    def __add__(x, y):
        if not isinstance(y, Jet):
            return Jet(x.c + y, x.u, x.b, x.r)
        return Jet(x.c + y.c, x.u + y.u, x.b + y.b, x.r + y.r)

    __radd__ = __add__

    def __neg__(x):
        return Jet(-x.c, -x.u, -x.b, x.r)

    def __sub__(x, y):
        return x + (-y)

    def __rsub__(x, y):
        return y + (-x)

    def __mul__(x, y):
        if not isinstance(y, Jet):
            return Jet(x.c * y, x.u * y, x.b * y, x.r * abs(y))
        ax, bx = x.norms()
        ay, by = y.norms()
        r = (
            abs(x.c) * y.r
            + abs(y.c) * x.r
            + ax * (by + y.r)
            + ay * (bx + x.r)
            + (bx + x.r) * (by + y.r)
        )
        return Jet(
            x.c * y.c,
            x.u * y.c + y.u * x.c,
            x.b * y.c + y.b * x.c + x.u.transpose() * y.u,
            r,
        )

    __rmul__ = __mul__


def ratio(a, b):
    return arb(a) / b


def ball(q):
    return ratio(q.numerator, q.denominator)


def jac(x, p, cube):
    columns = []
    for k in range(75):
        z = [arb_poly([v, int(i == k)]) for i, v in enumerate(x + p)]
        y, _ = equations(z[:37], z[37:], cube, ratio)
        columns.append([r[1] for r in y])
    return Mat(columns[:37]).transpose(), Mat(columns[37:]).transpose()


def verify(mode, data):
    x = [ratio(i, 10**15) for i in data["center"]]
    T = Mat(data["basis"]) * ratio(1, 10**10)
    r = [ratio(i, 10**13) for i in data["radii"]]
    center, eps, limits = box_data(mode)
    p = list(map(ball, center))
    eps = list(map(ball, eps))
    assert T.nrows() == 37 and T.ncols() == 36
    assert len(x) == 37 and len(r) == 36 and all(t > 0 for t in r)
    J, D = jac(x, p, bool(mode))
    B = (J * T).inv().mid()
    assert 0 not in B.det()
    L = -(T * B * D).mid()
    z = []
    for i in range(37):
        a = Mat(
            [
                [L[i, j] * eps[j] for j in range(38)]
                + [T[i, j] * r[j] for j in range(36)]
            ]
        )
        z.append(Jet(x[i], a))
    for j in range(38):
        a = Mat(1, N)
        a[0, j] = eps[j]
        z.append(Jet(p[j], a))
    f, g = equations(z[:37], z[37:], bool(mode), ratio)
    u = z[5].c + arb(0, norm(z[5].u))
    if mode:
        assert u > ball(limits[0]) and u < ball(limits[1])
    else:
        assert 0 not in u and abs(u) * ball(C) < ball(ETA)
    kappa = z[21].c - norm(z[21].u)
    guard = abs(g.c) - norm(g.u) - norm(g.b) - g.r
    assert kappa > 0 and guard > 0
    b0 = B * Mat([[v.c] for v in f])
    b1 = B * Mat([v.u.entries() for v in f])
    result = []
    for i in range(36):
        b1[i, 38 + i] -= r[i]
        b2 = sum((f[j].b * B[i, j] for j in range(36)), Mat(N, N))
        a0 = abs(b0[i, 0])
        a1 = sum(abs(b1[i, j]) for j in range(N))
        a2 = norm((b2 + b2.transpose()) * ratio(1, 2))
        a3 = sum(abs(B[i, j]) * f[j].r for j in range(36))
        result.append((a0 + a1 + a2 + a3) / r[i])
    assert all(t < 1 for t in result)
    print("box", mode, "range", u.lower().str(12), u.upper().str(12))
    print("kappa lower", kappa.str(12), "absolute guard lower", guard.str(12))
    print("max ratio", max(v.upper() for v in result).str(12), flush=True)


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ctx.prec = 184
    check()
    estimates()
    data = json.loads(
        Path(__file__).with_name("seven-cone-seeds.json").read_text(encoding="ascii")
    )
    assert len(data) == 6
    for mode, box in enumerate(data):
        verify(mode, box)
    print("PASS")


if __name__ == "__main__":
    main()
