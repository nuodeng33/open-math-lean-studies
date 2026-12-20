"""Critical odd directions. Generate the matrix from all seven chart equations."""

import math
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb

import sympy as sp
from flint import fmpz_mat, fmpz_mpoly_ctx
from odd_weights import principal
from radial_six import upstream

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

ctx = fmpz_mpoly_ctx.get(("x", "y", "z"))
x, y, z = ctx.gens()


def symbol():
    """Use columns of weights 3, 5, 7, 11. Eliminate G by its affine equation."""
    upstream()
    ss = list(principal())
    X, Y, Z = sp.symbols("x y z")
    names = sp.symbols("k U W L G Q Y")
    k0, u, w, l, g, q0, Y0 = names

    def cv(f):
        return sp.Poly.from_dict(
            {tuple(map(int, e)): sp.Rational(str(c)) for e, c in f.terms()}, *names
        ).as_expr()

    r = cv(ss[0][0][1])
    assert sp.diff(r, g) == 2 * u
    gv = -r.subs(g, 0) / (2 * u)
    vals = {k0: X / 256, u: X * Z / 4096, l: X * Y / 4096, w: X * w / 65536}
    out = []
    for i, j in enumerate([0, 2, 3, 4, 5, 6]):
        s0, r0, r1 = [
            sp.expand(cv(ss[t][0][j]).subs(g, gv).subs(vals)) for t in [0, 1, 3]
        ]
        a0, b0, c0 = [f.subs({q0: 0, w: 0, Y0: 0}) for f in [s0, r0, r1]]
        ff = [s0.coeff(v) for v in [q0, w, Y0]]
        assert (
            s0 - a0
            == r0 - b0
            == r1 - c0
            == sp.expand(sum(t * v for t, v in zip(ff, [q0, w, Y0])))
        )
        fac = (
            2 ** [28, 43, 42, 72, 71, 73][i]
            * Z ** [0, 1, 1, 2, 2, 2][i]
            / X ** [2, 3, 3, 5, 5, 5][i]
        )
        out.append(
            [
                ctx.from_dict(
                    {
                        m: int(c)
                        for m, c in sp.Poly(
                            sp.cancel(fac * f), X, Y, Z, domain=sp.ZZ
                        ).terms()
                    }
                )
                for f in ff + [a0 / 4, b0 / 32, c0 / 1024]
            ]
        )
    return out


M = symbol()


def quotient(f, g):
    a = f // g
    assert a * g == f
    return a


@lru_cache(None)
def det(i=(0, 1, 2, 3, 4, 5), j=(0, 1, 2, 3, 4, 5)):
    if len(i) == 1:
        return M[i[0]][j[0]]
    return sum(
        (-1) ** k * M[i[0]][r] * det(i[1:], j[:k] + j[k + 1 :]) for k, r in enumerate(j)
    )


def minor(i, j):
    return det(
        tuple(k for k in range(6) if k != i), tuple(k for k in range(6) if k != j)
    )


@lru_cache(None)
def base(n, a, b, d):  # coefficients of (a + b T)^i d^(n-i) (1+T)^(n-i)
    p = [
        [comb(i, j) * a ** (i - j) * b**j * d ** (n - i) for j in range(i + 1)]
        for i in range(n + 1)
    ]
    return fmpz_mat(
        [
            [
                sum(p[i][k] * comb(n - i, j - k) for k in range(min(i, j) + 1))
                for i in range(n + 1)
            ]
            for j in range(n + 1)
        ]
    )


@lru_cache(None)
def splitm(n, side):
    # h(t) polynomial in t=(u-0)/(1-u) for u in [0,1]; u->u/2 so t-> t/(2+t), u->(u+1)/2 so t->1+2t
    if side == 0:
        return fmpz_mat(
            [
                [
                    2 ** (n - j) * comb(n - i, j - i) if j >= i else 0
                    for i in range(n + 1)
                ]
                for j in range(n + 1)
            ]
        )
    return fmpz_mat(
        [
            [2**j * comb(i, j) if i >= j else 0 for i in range(n + 1)]
            for j in range(n + 1)
        ]
    )


def sign(m):
    if not m[0, 0]:
        return 0
    if m[0, 0] > 0:
        return int(all(r > 0 for r in m.entries()))
    return -int(all(r < 0 for r in m.entries()))


def prep(f, xi, ss, box, d, deg=None):
    a, b, c = (xi + 1) % 3, (xi + 2) % 3, xi
    u = box[c][ss]
    n = deg or tuple(map(int, f.degrees()))
    t = fmpz_mat(n[a] + 1, n[b] + 1)
    vals = [u**i * d ** (n[c] - i) for i in range(n[c] + 1)]
    for m, w in f.terms():
        t[m[a], m[b]] += w * vals[m[c]]
    return base(n[a], *box[a], d) * t * base(n[b], *box[b], d).transpose()


def cap(M, kind):
    # Upper bounds for nonnegative kernel ratios using aligned coefficients.
    v, u, r, s = M
    D = 10**5

    def upper(a, b):
        return max(
            0, max(-((-D * int(x)) // int(y)) for x, y in zip(a.entries(), b.entries()))
        )

    if kind == -1 and sign(u):
        t = upper(v, u)
        return t * upper(r, u) < D**2 and t**3 * upper(s, u) < D**4
    if kind == 1 and sign(v):
        t = upper(u, v)
        return (sign(r) and t * upper(u, r) < D**2) or (
            sign(s) and t**3 * upper(u, s) < D**4
        )
    return False


def face(xi, ss, box, d, sg, kind=0):
    fs = [quotient(det(), z**3)] + [
        (-1) ** j * quotient(minor(i, j), z**2) * sg[j - 2]
        for i in (5, 3, 4, 2, 1, 0)
        for j in (2, 3, 4, 5)
    ]
    degs = tuple(max(int(p.degrees()[j]) for p in fs) for j in range(3))
    depth = 0

    def rec(source, level, rng):
        nonlocal depth
        depth = max(depth, level)
        tab = {}

        def get(i):
            if i not in tab:
                tab[i] = source(i)
            return tab[i]

        if sign(get(0)):
            return 1
        for i in range(1, len(fs), 4):
            signs = set()
            for j in range(i, i + 4):
                s = sign(get(j))
                if s and -s in signs:
                    return 1
                if s:
                    signs.add(s)
            if kind and cap([get(k) for k in range(i, i + 4)], kind):
                return 1
        if level > 40:
            raise ValueError((xi, ss, level, rng))

        def sub(side):
            ax = level % 2

            def shifted(j):
                g = get(j)
                return (
                    splitm(g.nrows() - 1, side) * g
                    if ax == 0
                    else g * splitm(g.ncols() - 1, side).transpose()
                )

            a, b = rng[ax]
            temp = rng[:]
            temp[ax] = [(a, (a + b) / 2), ((a + b) / 2, b)][side]
            return rec(shifted, level + 1, temp)

        return sub(0) + sub(1)

    count = rec(
        lambda i: prep(fs[i], xi, ss, box, d, degs if kind else None),
        0,
        [tuple(map(Q, box[(xi + j) % 3])) for j in (1, 2)],
    )
    print(xi, ss, count, depth, flush=True)


def boundary(box, sg, d=1000, kind=0):
    for i in range(3):
        for ss in range(2):
            face(i, ss, box, d, sg, kind)


bn = [(180, 720), (410, 755), (65, 170)]
bp = [(5, 420), (660, 870), (105, 166)]


def xaction(A, m):
    return [
        sum(
            (m[j] * a for j, a in enumerate(row) if a),
            fmpz_mat(m[0].nrows(), m[0].ncols()),
        )
        for row in A.tolist()
    ]


def prep3(f, box, d):
    n = tuple(map(int, f.degrees()))
    mat = [fmpz_mat(n[1] + 1, n[2] + 1) for _ in range(n[0] + 1)]
    for (i, j, k), coef in f.terms():
        mat[i][j, k] = coef
    a, b, c = (base(t, *r, d) for t, r in zip(n, box))
    return xaction(a, [b * m * c.transpose() for m in mat])


def sign3(m):
    s = sign(m[0])
    return s if s and all(sign(a) == s for a in m[1:]) else 0


def split3(m, ax, side):
    if ax == 0:
        return xaction(splitm(len(m) - 1, side), m)
    if ax == 1:
        b = splitm(m[0].nrows() - 1, side)
        return [b * g for g in m]
    c = splitm(m[0].ncols() - 1, side).transpose()
    return [g * c for g in m]


def interior(box, small, d=1000, ds=10**6, cols=(0, 1, 2, 5)):
    fs = [quotient(det(t, cols), z) for t in combinations(range(6), 4)]
    order = [0, 1, 2, 6, 7, 9, 10, 11, 12, 3, 4, 5, 8, 13, 14]
    depth = 0

    def rec(source, level, rng):
        nonlocal depth
        depth = max(depth, level)
        if small and all(
            u * d <= a * ds and b * ds <= v * d for (a, b), (u, v) in zip(rng, small)
        ):
            return 1
        tab = {}

        def get(i):
            if i not in tab:
                tab[i] = source(i)
            return tab[i]

        for i in order:
            if sign3(get(i)):
                return 1
        if level > 70:
            raise ValueError((level, rng))

        def sub(side):
            ax = level % 3

            def shifted(j):
                return split3(get(j), ax, side)

            a, b = rng[ax]
            temp = rng[:]
            temp[ax] = [(a, (a + b) / 2), ((a + b) / 2, b)][side]
            return rec(shifted, level + 1, temp)

        return sub(0) + sub(1)

    count = rec(lambda i: prep3(fs[i], box, d), 0, [(Q(a), Q(b)) for a, b in box])
    print("interior", count, depth, flush=True)


bm = [(700, 1200), (940, 990), (200, 240)]


def small(rad=10000, j=5):
    root = {
        5: (37662082, 72350528, 12548309),
        1: (110314715, 97103867, 22676826),
        3: (2791481183, 84078831, 2310273),
    }
    return [(u - rad, u + rad) for u in root[j]]


def center(box, pivot, sg, d=10**8, idx=5):
    a = det(pivot, (0, 1, idx))
    b = -det(pivot, (0, 1, 2))
    if sign3(prep3(a, box, d)) * sign3(prep3(b, box, d)) != sg:
        return False
    G = [
        quotient(det(pivot + (i,), (0, 1, 2, idx)), z)
        for i in range(6)
        if i not in pivot
    ]
    rr = [(a + b) // 2 for a, b in box]
    deg = max(int(f.total_degree()) for f in G)

    def val(f):
        return sum(
            c * d ** (deg - sum(m)) * math.prod(u**v for u, v in zip(rr, m))
            for m, c in f.terms()
        )

    J = [[val(f.derivative(i)) for i in range(3)] for f in G]
    assert fmpz_mat(J).det()
    for i in range(3):

        def cof(j, i=i):
            r = (j + 1) % 3
            s = (j + 2) % 3
            h = (i + 1) % 3
            t = (i + 2) % 3
            return J[r][h] * J[s][t] - J[r][t] * J[s][h]

        f = sum(cof(j) * G[j] for j in range(3))
        if sign(prep(f, i, 0, box, d)) * sign(prep(f, i, 1, box, d)) != -1:
            return False
    return True


bl = [(350, 6000), (940, 1110), (190, 340)]


def shear():
    # Old Y = new Y + 3 Z / 4. Clear one common positive denominator.
    global M

    def f(p):
        assert not p or p.degrees()[1] <= 8
        return (
            sum(
                c * x**i * (4 * y + 3 * z) ** j * z**k * 4 ** (8 - j)
                for (i, j, k), c in p.terms()
            )
            if p
            else ctx.constant(0)
        )

    M = [[f(p) for p in r] for r in M]
    det.cache_clear()


bzs = [(27000, 32000), (839, 845), (18, 125)]


def inside(box, s, d=1000):
    return all(a * 10**8 < l * d < r * d < b * 10**8 for (a, b), (l, r) in zip(box, s))


def last():
    boundary(bl, (1, -1, 1, 1), kind=-1)
    s = small(100000, 1)
    assert inside(bl, s)
    assert center(s, (0, 1, 2), 1)
    interior(bl, s, 1000, 10**8)
    shear()
    boundary(bzs, (1, 1, 1, 1), kind=1)
    s = [(p - r, p + r) for (p, _), r in zip(small(0, 3), (1000000, 1000, 10000))]
    assert inside(bzs, s)
    assert center(s, (0, 1, 2), 1, idx=3)
    interior(bzs, s, 1000, 10**8, (0, 1, 2, 3))
    interior(bzs, [], 1000, 10**8, (0, 1, 3, 5))


def prove(box, sg, j, d=1000):
    s = small(100000, j)
    assert inside(box, s, d)
    boundary(box, sg, d)
    assert center(s, (0, 1, 2), sg[-1])
    interior(box, s, d, 10**8)


if __name__ == "__main__":
    prove(bm, (1, -1, -1, 1), 1)
    prove(bn, (1, -1, -1, -1), 5)
    prove(bp, (1, 1, 1, -1), 5)

    for b in (bn, bp):
        for cols in ((0, 1, 4, 5), (0, 1, 3, 5)):
            interior(b, [], 1000, 10**8, cols)
    last()
