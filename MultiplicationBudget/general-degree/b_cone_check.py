"""Ball verifier for the translated B cone. No numerical search tools needed."""

from flint import arb, arb_mat, arb_poly, ctx

from b_cone import system, weights

ctx.prec = 192
n = 38
initial = [
    24526830859260132,
    -51627516658490020,
    17221240524867894,
    -26686925815865670,
    31938978075549573,
    23264751777064020,
    -22794715665738582,
    -28318528351724823,
    26812926990931224,
    28641037820422648,
    -20413285039449402,
    27606255942576184,
]
scales = [17, 17, 18, 17, 17, 16, 17, 16, 17, 18, 18, 19]
rads = [
    117963,
    215312,
    38832,
    214374,
    235263,
    331675,
    365658,
    131387,
    3731,
    24986,
    20079,
    94540,
]  # /10^9


def sumabs(m):
    return sum(abs(x) for x in m.entries())


class Jet:
    def __init__(self, c, a, b=None, r=0):
        self.c = c
        self.a = a
        self.b = b if b is not None else arb_mat(n, n)
        self.r = r

    def __add__(x, y):
        if not isinstance(y, Jet):
            return Jet(x.c + y, x.a, x.b, x.r)
        return Jet(x.c + y.c, x.a + y.a, x.b + y.b, x.r + y.r)

    __radd__ = __add__

    def __neg__(x):
        return Jet(-x.c, -x.a, -x.b, x.r)

    def __sub__(x, y):
        return x + (-y)

    def __rsub__(x, y):
        return y + (-x)

    def __mul__(x, y):
        if not isinstance(y, Jet):
            return Jet(x.c * y, x.a * y, x.b * y, x.r * abs(y))
        X, Y = sumabs(x.a), sumabs(y.a)
        C, D = sumabs(x.b), sumabs(y.b)
        r = (
            abs(x.c) * y.r
            + abs(y.c) * x.r
            + X * (D + y.r)
            + Y * (C + x.r)
            + (C + x.r) * (D + y.r)
        )
        return Jet(
            x.c * y.c,
            x.a * y.c + y.a * x.c,
            x.b * y.c + y.b * x.c + x.a.transpose() * y.a,
            r,
        )

    __rmul__ = __mul__


def jac(x, fn=system):
    z = x + [arb(0)] * 26
    y = fn(x, z[12:], rat=lambda p, q: arb(p) / q)
    J = []
    for k in range(n):
        u = [arb_poly([v, int(i == k)]) for i, v in enumerate(z)]
        J.append([v[1] for v in fn(u[:12], u[12:], rat=lambda p, q: arb(p) / q)])
    return (
        arb_mat([[v] for v in y]),
        arb_mat(J[:12]).transpose(),
        arb_mat(J[12:]).transpose(),
    )


def bound(x, eps, view, B, L, fn):
    bounds = [
        v + sum(abs(L[i, j]) * eps[j] for j in range(26)) for i, v in enumerate(view)
    ]
    z = x + [arb(0)] * 26
    A = arb_mat(n, n)
    for i, r in enumerate(view):
        A[i, i] = r
        for j in range(26):
            A[i, 12 + j] = L[i, j] * eps[j]
    for j in range(26):
        A[12 + j, 12 + j] = eps[j]
    v = [Jet(t, arb_mat([row])) for t, row in zip(z, A.tolist(), strict=True)]
    f = fn(v[:12], v[12:], rat=lambda a, b: arb(a) / b)
    b0 = B * arb_mat([[f0.c] for f0 in f])
    b1 = B * arb_mat([f0.a.entries() for f0 in f])
    cert = []
    for i, r in enumerate(view):
        b1[i, i] -= r
        a0 = abs(b0[i, 0])
        a1 = sum(abs(q) for q in b1.tolist()[i])
        b2 = sum((ff.b * B[i, j] for j, ff in enumerate(f)), arb_mat(n, n))
        a2 = sumabs((b2 + b2.transpose()) * arb(1) / 2)
        a3 = sum(abs(B[i, j]) * ff.r for j, ff in enumerate(f))
        cert.append((a0 + a1 + a2 + a3) / r)
    return bounds, cert


def verify():
    x = [arb(a) / 10**k for a, k in zip(initial, scales, strict=True)]
    for _ in range(4):
        f, J, D = jac(x)
        x = [(a - v).mid() for a, v in zip(x, J.solve(f).entries(), strict=True)]
    f, J, D = jac(x)
    B = J.inv().mid()
    L = -(B * D).mid()
    assert not B.det().contains(0)
    eta = arb(315) / 10000
    eps = [eta**k for k in weights]
    view = [arb(k) / 10**9 for k in rads]
    bounds, cert = bound(x, eps, view, B, L, system)
    print(
        "center",
        x[-1].str(18),
        "lower",
        (x[-1] - bounds[-1]).str(18),
        "upper",
        (x[-1] + bounds[-1]).str(18),
        flush=True,
    )
    print("relative bounds", *[v.str(7) for v in cert], flush=True)
    print("cone factor", (eta / (x[-1] + bounds[-1])).str(13), flush=True)
    assert all(v < 1 for v in cert)
    assert x[-1] - bounds[-1] > arb(1) / 500
    assert x[-1] + bounds[-1] < eta / 9
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("enable assertions")
    verify()
