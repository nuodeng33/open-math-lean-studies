"""Exact highest Laurent coefficients for the guard at infinity."""

from functools import cache

import check as formal
import flint as fl
import sympy as s

ctx = fl.fmpq_mpoly_ctx.get(
    [
        "m",
        "A",
        "d",
        "r",
        "x",
        "k",
        "l",
        "j",
        "i",
        "u",
        "v",
        "w",
        "b",
        "t",
        "h",
        "a",
        "g",
        "C",
        "Y",
        "Z1",
        "Z2",
        "Z3",
        "Z4",
        "B1",
        "B2",
        "B3",
        "B4",
        "n16",
        "n14",
        "n13",
        "n11",
        "n9",
        "n7",
        "n8",
        "n5",
        "n3",
    ]
)
zero = ctx.constant(0)
one = ctx.constant(1)
neg = -10000


class Jet:
    def __init__(self, tup=()):
        self.t = list(tup)
        self.d = max([i for i, v in tup] + [neg])

    def co(self, i):
        return next((z for k, z in self.t if k == i), zero)

    def __add__(self, v):
        if not isinstance(v, Jet):
            v = const(v)
        return make(self.t + v.t)

    __radd__ = __add__

    def __neg__(self):
        return Jet([(i, -v) for i, v in self.t])

    def __sub__(self, v):
        return self + (-v)

    def __rsub__(self, v):
        return (-self) + v

    def __mul__(self, v):
        if not isinstance(v, Jet):
            v = const(v)
        return make(
            [
                (i + j, a * b)
                for i, a in self.t
                for j, b in v.t
                if i + j >= self.d + v.d - cut
            ]
        )

    __rmul__ = __mul__

    def __truediv__(self, n):
        return Jet([(i, v / n) for i, v in self.t])


def const(v):
    return Jet([(0, one * v)])


def scale(v, i):
    return Jet([(i, one * v)])


def make(terms):
    if not terms:
        return Jet()
    d = max(i for i, v in terms)
    z = {}
    for i, v in terms:
        if i >= d - cut:
            z[i] = z.get(i, zero) + v
    return Jet(list(z.items()))


def slot(v, i):
    return v[i] if 0 <= i < len(v) else Jet()


def add(a, b, t=1):
    return [slot(a, i) + t * slot(b, i) for i in range(max(len(a), len(b)))]


def product(u, v):
    return [
        sum(z * slot(v, i - j) for j, z in enumerate(u))
        for i in range(len(u) + len(v) - 1)
    ]


def determinant(B):
    @cache
    def rec(mask):
        if mask == 0:
            return const(1)
        row = B[len(B) - mask.bit_count()]
        val = Jet()
        s = 1
        for j, v in enumerate(row):
            if mask >> j & 1:
                if v.t:
                    val = val + s * v * rec(mask ^ (1 << j))
                s = -s
        return val

    return rec((1 << len(B)) - 1)


def raw(mode):
    """Modes y, s give resultant bounds, D and yy keep the extra equations.

    Here u,v,w,b,t,h,a are slots 0..6 of the fixed part of [T]_+.
    The gate guard has already been set to zero in chi.
    """

    def lit(name):
        return ctx.gens()[ctx.names().index(name)]

    (
        m,
        A,
        d,
        r,
        x,
        k,
        l,
        j,
        i,
        u,
        v,
        w,
        b,
        t,
        h,
        a,
        g,
        _C,
        _Y,
        Z1,
        Z2,
        Z3,
        Z4,
        B1,
        B2,
        B3,
        B4,
        *low,
    ) = map(const, ctx.gens())
    q0 = 3 if mode == "y" else 1
    q = scale(1, q0)
    qi = scale(1, -q0)
    y = scale(lit("Y"), {"y": 4, "yy": 2, "s": 0, "D": 0}[mode])
    c = scale(lit("C"), {"y": 4, "yy": 2, "s": 3, "D": 3}[mode])
    chi = A * l + x * k - 2 * k * l
    L = [Jet(), l, k, Jet(), const(1)]
    D = [c, y, r, chi, d, x, A, Jet(), const(1)]
    K = [j, l, k, Jet(), const(1)]
    R = [i, x - l, A - k, Jet(), const(1)]
    M = [u, v, w, b, t, h, a, chi + A * l + x * k, g, x + l, A + k, Jet(), const(1)]
    M = add(add(M, product([c, y], K), const(-1) / 2), R, q * q / 2)
    S2 = -3 * y * y / 8 + q * q * Z1 + c * Z2 + y * Z3 + Z4
    S1 = -5 * q * q * y / 4 - 3 * c * y / 4 + q * q * B1 + c * B2 + y * B3 + B4
    N = add([q * u for u in D], [Jet(), S1, S2], qi)
    m = scale(lit("m"), {"y": 9, "yy": 4, "s": 3, "D": 4}[mode]) + (
        q * c / 2 if mode == "s" else Jet()
    )
    W = add(M, N)
    Mm = M[:]
    Mm[0] += m
    Nn = add(N, L, m * qi)
    P = add(Mm, Nn)
    base = product(D, product(P, add(Mm, Nn, -1)))
    DN = product(D, N)
    DL = product(D, L)
    # Allow each low slot to have the form q^4 n_i.
    ys = dict(
        zip(
            (16, 14, 13, 11, 9, 7, 8, 5, 3),
            (scale(v.co(0), 4 * q0) for v in low),
            strict=True,
        )
    )

    def row(t):
        a1 = 2 * m * qi * (slot(W, t) - slot(DL, t)) if t in (8, 5, 3) else Jet()
        return [slot(P, t - j) for j in (0, 1, 2, 4)] + [
            a1 - 2 * DN[t],
            ys[t] - base[t],
        ]

    def sub(a, b, h):
        return [t - h * w for t, w in zip(a, b)]

    top = [row(t) for t in (16, 13, 11, 9, 7)]
    U = sub(row(5), row(8), x)
    V = sub(row(3), row(8), chi)

    def det(R):
        return determinant(top + [R])

    if mode != "D":
        return det(U), det(V), det(sub(V, U, k)), det(row(14))
    r16, r13, r14, r11 = row(16), row(13), row(14), row(11)
    p = x + l

    def eliminate(r):
        r = sub(r, r14, r[2])
        r = sub(r, r13, r[1])
        return sub(r, r16, r[3])

    r9 = eliminate(row(9))

    def comp(t):
        t = eliminate(t)
        return sub([p * u for u in t], r9, t[0])[4:]

    A1 = eliminate(r11)
    f5, f3 = comp(U), comp(V)
    return (*A1[4:], *f5, *f3, f5[0] * f3[1] - f5[1] * f3[0])


cut = 4


def check_terms(v, bound, degree):
    # Nominal valuation is retained even on cancellation.
    assert v.d - cut <= bound
    for j, z in v.t:
        if j > bound:
            assert not z
        if j == bound:
            assert z.degrees()[0] <= degree


def check():
    a, b, h, c = raw("y")
    check_terms(a, 27, 2)
    check_terms(h, 26, 2)
    check_terms(c, 19, 0)
    a, b, h, c = raw("s")
    for v in [a, b]:
        check_terms(v, 8, 3)
    check_terms(c, 6, 0)
    dd = raw("D")
    assert all(not z for j, z in dd[0].t)
    check_terms(dd[1], 4, 1)
    check_terms(dd[-1], 12, 4)
    rows = raw("yy")
    three = [rows[j] for j in (0, 1, 3)]
    assert three[-1].co(9).degrees()[0] == 0
    for v, bd in zip(three, (13, 13, 9), strict=True):
        assert v.d == bd
        for j in range(bd - 2, bd + 1):
            z = v.co(j)
            if j >= bd - 1:
                assert not any(e > 0 for e in z.degrees()[-9:])
                assert not z.subs({"C": fl.fmpq(13, 9), "m": 0})
    print("Laurent jets and first cancellations verified.")
    return dd, three


def identities():
    Fm = formal
    A, x, y, r, c, q = Fm.A, Fm.x, Fm.y, Fm.r, Fm.c, Fm.q
    Y = [s.S.One, s.S.Zero, *Fm.V[2:]]
    D, k, l, T, F, G = Fm.high(Fm.eta, Y, x, y)
    chi = D[5]
    h = chi - A * l - x * k + 2 * k * l
    beta = (4 * x - Y[3]) / 2
    gamma = (4 * A - Y[2]) / 2
    e, b = -2 * F.diff(y), -2 * F.diff(r)
    sigma = G.diff(c)
    tau = s.expand(sigma - beta * e - gamma * b)
    assert F.diff(y, r) == s.Rational(3, 4)
    assert s.degree(F, r) == 1 and s.degree(F, y) == 1 and s.degree(F, q) == 2
    assert s.degree(G, q) == 2 and s.degree(G, c) == 1
    assert not tau.has(y, c, r, q)
    assert not s.expand(F.coeff(q, 2) - h / 2)
    assert not G.coeff(q, 2).has(y, r, c)
    assert not s.expand(G.coeff(y, 2) + 3 * beta / 4)
    j = T[4] - A * k - Fm.d
    for i in range(13):
        p = T[12 - i]
        assert not s.expand(
            p.diff(y) + [0, j, l, k, 0, 1, 0, 0, 0, 0, 0, 0, 0][i] * s.S.Half
        )
        assert not s.expand(
            p.diff(c) + [j, l, k, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0][i] * s.S.Half
        )
        if i:
            assert not s.expand(
                p.coeff(q, 2)
                - [0, x - l, A - k, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0][i] * s.S.Half
            )
        assert not p.coeff(q, 2).has(y, c)
    for i, p in enumerate(
        (-T[14] + 3 * y * y / 8, -T[15] + 5 * q * q * y / 4 + 3 * c * y / 4)
    ):
        assert all(a + b + d <= 1 for a, b, d in s.Poly(p, q, c, y).monoms() if a != 2)
        assert not p.coeff(q, 2).has(y, c)
    # Compatibility from the fourth large row.
    assert not s.expand(T[6] - Fm.d * k - x * l - r - A * j - e)
    assert not s.expand(T[7] - chi * k - Fm.d * l - y - x * j - b)
    g = T[9] - chi * j - r * l - y * k
    assert not s.expand(2 * (b * k + e * l - g) - 4 * tau)
    # The row combination of (2) on the remaining factors.
    X = Fm.X
    L = X**4 + k * X**2 + l * X
    DD = sum(z * X ** (8 - j) for j, z in enumerate(D))
    p9, t10, w7 = x + l, A + k, chi + A * l + x * k

    def combo(v):
        z = s.expand(v)
        return s.expand(
            z.coeff(X, 11)
            - p9 * z.coeff(X, 14)
            - t10 * z.coeff(X, 13)
            + (2 * p9 * t10 - w7) * z.coeff(X, 16)
        )

    assert not s.expand(combo(DD**2) - h)
    assert not combo(DD * L**2)
    assert not combo(DD * L * X) and not combo(DD * L * X**2)
    print("Unrestricted high input dependencies verified.")
