"""Valuation checks for A-PARITY. No persistent symbolic cache."""

import itertools
from collections import defaultdict
from fractions import Fraction as F
from math import comb

import numpy as np
import sympy as s

if not __debug__:
    raise RuntimeError("Enable assertions.")

import a_negative as core

x, g, Y, Z = s.symbols("x g Y Z")
M = core.M


from functools import lru_cache

from flint import fmpq, fmpq_mpoly_ctx

ctx = fmpq_mpoly_ctx.get(("x", "g"))
A = [
    [ctx.from_dict({a: fmpq(str(c)) for a, c in s.Poly(f, x, g).terms()}) for f in row]
    for row in M.tolist()
]


@lru_cache(None)
def subdet(ks):
    if len(ks) == 1:
        return A[5][ks[0]]
    return sum(
        (-1) ** i * A[6 - len(ks)][j] * subdet(ks[:i] + ks[i + 1 :])
        for i, j in enumerate(ks)
    )


dets = {}
for k in itertools.combinations(range(11), 4):
    val = subdet((0, 1, *[j + 2 for j in k]))
    if not val:
        continue
    dets[k] = {t: s.Rational(str(c)) for t, c in val.terms()}

fac = []
idx = {}
for ky, poly in dets.items():
    ff = ctx.from_dict({t: fmpq(str(c)) for t, c in poly.items()})
    scale, f = ff.factor()
    prod = ctx.constant(scale)
    idx[ky] = []
    for pol, n in f:
        prod *= pol ** int(n)
        s0 = s.Poly.from_dict(
            {tuple(map(int, t)): s.Rational(str(c)) for t, c in pol.terms()},
            x,
            g,
            domain=s.QQ,
        )
        if s0 not in fac:
            fac.append(s0)
        idx[ky].append((fac.index(s0), int(n)))
    assert prod == ff
assert len(dets) == 295
print("Pluecker coordinates", len(dets), "factors", len(fac))


def base_ranks():
    # Finite nonzero x, also before imposing F=0.
    for c in (6, 12):
        minors = [
            M[rows, [0, 1, 2, c]].det(method="domain-ge")
            for rows in itertools.combinations(range(6), 4)
        ]
        assert (
            s.groebner(minors, x, g, domain=s.QQ, order="grevlex").reduce(
                x**2 * (4 * x + 3) ** 6
            )[1]
            == 0
        )
    L = core.R[:, [0, 1, 6, 7, 8, 9, 10, 11, 12]]
    minors = [
        L[:, cols].det(method="domain-ge")
        for cols in itertools.combinations(range(9), 5)
    ]
    T = s.groebner(minors, g, x, domain=s.QQ, order="lex")
    assert not T[-1].has(g)
    assert s.Poly(T[-2], g).degree() == 1
    assert s.Poly((4 * x + 3) ** 3, x).rem(s.Poly(T[-2].diff(g), x)).is_zero
    assert s.groebner([*T, core.F], g, x, domain=s.QQ).reduce((4 * x + 3) ** 4)[1] == 0
    assert (
        s.groebner([core.F, core.F.diff(g), core.F.diff(x)], g, x, domain=s.QQ).reduce(
            4 * x + 3
        )[1]
        == 0
    )
    print("Finite ranks and smoothness verified.")


def more_ends():
    _p, _m, w, u, v, z = core.p, core.m, core.w, core.u, core.v, core.z
    P = core.P
    a = Y
    cubic = 3 * a**3 - 9 * a**2 - a - 1
    D = core.D
    H = s.zeros(6, 6)

    def red(q):
        return s.rem(s.expand(q), cubic, a)

    for (i, j), poly in D.items():
        degree = 12 + int(i >= 3) + int(j >= 3)
        assert poly.total_degree() <= degree
        h = red(sum(c * a**k for (l, k), c in poly.terms() if k + l == degree))
        for k in range(j - i):
            if (i + k >= 3) == (j - 1 - k >= 3) and degree == 13 + int(i + k >= 3):
                H[i + k, j - 1 - k] += h * P[i] * P[j]
    assert all(H[i, j] == 0 for i in range(3) for j in range(3) if i + j < 2)
    K = s.cancel(-red(H[3:, 3:].det()) / (w * z))
    signs = {
        (2, 2, 0, 0): 1,
        (1, 0, 3, 0): -1,
        (1, 1, 1, 1): -1,
        (0, 1, 0, 3): 1,
        (0, 0, 2, 2): 1,
    }
    assert set(s.Poly(K, z, w, u, v).monoms()) == set(signs)
    for power, coef in s.Poly(K, z, w, u, v).terms():
        assert all(c * signs[power] > 0 for c in s.Poly(coef, Y).all_coeffs())
        print("K", power, coef)
    assert H[0, 2] == H[1, 1] == H[2, 0]
    assert all(q > 0 for q in s.Poly(s.cancel(H[0, 2] / w), Y).all_coeffs())
    print("large x: top block pivots", H[0, 2], H[1, 1], H[2, 0])

    # Two other small-x ends and the double end.
    def coeffs(g0, scale, rel, N):
        # g0 is the initial Taylor polynomial in t. x=t^scale.
        def ring(q):
            return s.rem(q, rel, Y) if rel else q

        def pw(g0):
            out = [[s.S.One] + [s.S.Zero] * N]
            for _ in range(12):
                out.append(
                    [
                        ring(
                            sum(
                                out[-1][n - k] * g0[k]
                                for k in range(min(n + 1, len(g0)))
                            )
                        )
                        for n in range(N + 1)
                    ]
                )
            return out

        def term(T, ff, n):
            return ring(
                sum(
                    c * T[k][n - scale * j]
                    for (j, k), c in ff.terms()
                    if n >= scale * j
                )
            )

        F0 = s.Poly(core.F, x, g)
        for n in range(len(g0), N):
            T = pw(g0)
            a0 = term(T, F0, n + scale - 1)
            if rel:
                g0.append(ring(-a0 * Y / 18))
            else:
                g0.append(-a0 / F0.diff(g).as_expr().subs({x: 0, g: g0[0]}))
        T = pw(g0)
        assert all(not term(T, F0, n) for n in range(N + scale - 1))
        return T, term

    T, term = coeffs([s.Rational(1, 4)], 1, None, 7)
    terms = {}
    for (i, j), f in D.items():
        low = next(n for n in range(7) if term(T, f, n))
        c = term(T, f, low)
        for k in range(j - i):
            pos = (i + k, j - 1 - k)
            if pos not in terms or low < terms[pos][0]:
                terms[pos] = [low, c * P[i] * P[j]]
            elif low == terms[pos][0]:
                terms[pos][1] += c * P[i] * P[j]
    ans = 0
    for perm in itertools.permutations(range(6)):
        n = sum(terms[i, j][0] for i, j in enumerate(perm))
        assert n >= 15
        if n == 15:
            flips = sum(
                perm[i] > perm[j] for i, j in itertools.combinations(range(6), 2)
            )
            ans += (-1) ** flips * s.prod(terms[i, j][1] for i, j in enumerate(perm))
    co, li = s.factor_list(s.cancel(ans / z))
    assert co > 0 and all(not n % 2 for k, n in li)

    rel = Y**2 - s.Rational(3, 2)
    T, term = coeffs([s.Rational(1, 2), Y], 2, rel, 17)
    # Every coefficient B_ij has order >=5+i+j. Show order 60
    # is attained for generic labels by testing all labels equal to one.
    test = s.zeros(6, 6)
    for (i, j), f in D.items():
        assert all(not term(T, f, n) for n in range(4 + i + j))
        co = term(T, f, 4 + i + j)
        for k in range(j - i):
            test[i + k, j - 1 - k] += co
    assert s.rem(test.det(method="domain-ge"), rel, Y) != 0
    print("small x: positive paired leading coefficients verified.")


base_ranks()
more_ends()


def finite_edge():
    # Three projected rows near g=infty, x finite.
    # Last 3 auxiliary columns T_0,T_4,T_6 are constant pivots after rescaling.
    R = core.R[:, [0, 1, 6, 10, 12]]
    den = s.Poly(R.det(method="domain-ge"), g)
    assert den.degree() == 4
    assert s.expand(den.LC() - 32 * (4 * x + 3) ** 2) == 0
    extra = (2, 3, 4, 5, 8, 9, 7, 11)
    degrees = (
        (3, 1, 1, 0, 0, 0, 0, 0),
        (3, 1, 1, 0, 0, 0, 0, -2),
        (5, 3, 3, 3, 1, 2, 2, 1),
    )
    for i in range(3):
        for k, col in enumerate(extra):
            A = R.copy()
            A[:, i + 2] = -core.R[:, col]
            num = s.Poly(A.det(method="domain-ge"), g)
            assert num.degree() <= den.degree() + degrees[i][k]
            if (i, col) == (0, 11):
                assert s.expand(2 * (4 * x + 3) * num.LC() + 3 * den.LC()) == 0
    # At kappa=0, the first two rows solve for Y3 coefficients u,v.
    # The last limiting equation is proportional to p/2 + w*s^2*x.
    for col in (7, 9):
        A = R.copy()
        A[:, 4] = -core.R[:, col]
        num = s.Poly(A.det(method="domain-ge"), g)
        assert num.degree() == 6 and s.expand(2 * num.LC() + den.LC()) == 0
    print("finite x and g at infinity verified.")


finite_edge()


def initial(sg):
    return {
        i: {(F(sg * a), int(b)): s.Rational(v) for (a, b), v in f.terms()}
        for i, f in enumerate(fac)
    }


def lead(data):
    pts = {}
    for a, k in data:
        if k not in pts or a < pts[k]:
            pts[k] = a
    hull = []
    for k, a in sorted(pts.items(), reverse=True):
        while len(hull) > 1 and F(a - hull[-1][1], hull[-1][0] - k) <= F(
            hull[-1][1] - hull[-2][1], hull[-2][0] - hull[-1][0]
        ):
            hull.pop()
        hull.append((k, a))
    return hull


def changes(D, pos):
    out = defaultdict(set)
    for i, data in D.items():
        h = lead(data)
        for (k, a), (l, b) in itertools.pairwise(h):
            t = F(b - a, k - l)
            if t > 0 or not pos:
                out[t].add(i)
    return out


def ini(data, t):
    val = min(a + k * t for a, k in data)
    return val, {k: data[a, k] for a, k in data if a + k * t == val}


def splitroot(D, t, ks, m0=None):
    factor = defaultdict(list)
    for i in ks:
        _val, res = ini(D[i], t)
        if m0 is None:
            p = s.Poly.from_dict({(k,): v for k, v in res.items()}, Z, domain=s.QQ)
            for ff, n in p.factor_list()[1]:
                if ff.eval(0) != 0:
                    factor[ff.monic()].append((i, n))
        else:
            if max(res) - min(res) == 1:
                u = res[min(res)]
                v = res[max(res)]
                b = s.rem(-u * s.invert(v, m0, Y), m0, Y)
                factor[b].append((i, 1))
            else:
                print("ALERT", i, t, m0, res)
                raise RuntimeError
    return factor


def newbase(f, m0):
    if m0 is None:
        if f.degree() == 1:
            return -f.nth(0), None
        return Y, f.as_expr().subs(Z, Y)
    return f, m0


def shift(data, t, co, m):
    nd = defaultdict(int)
    for (a, k), v in data.items():
        q = 1
        for i in range(k + 1):
            nd[a + k * t, k - i] += comb(k, i) * v * q
            q *= co
    if m is not None:
        nd = {k: s.rem(v, m, Y) for k, v in nd.items()}
    return {k: v for k, v in nd.items() if v}


e = [(1, 3, 0, 0), (1, 1, 1, 0), (2, 1, 1, 1), (3, 1, 1, 1)] + [
    (k, 0, 0, k // 2) for k in range(7)
]
weights = {ky: tuple(map(sum, zip(*(e[i] for i in ky)))) for ky in idx}
names = "XABCKPMWUVZ"
import math
from functools import lru_cache

from scipy.spatial import ConvexHull


def det(a):
    n = len(a)
    if n == 1:
        return a[0][0]
    if n == 2:
        return a[0][0] * a[1][1] - a[1][0] * a[0][1]
    if n == 3:
        (x, y, z), (a, b, c), (i, j, k) = a
        return x * (b * k - c * j) + y * (i * c - a * k) + z * (a * j - b * i)
    return sum(
        (-1) ** i * v * det([r[:i] + r[i + 1 :] for r in a[1:]])
        for i, v in enumerate(a[0])
        if v
    )


def plane(rows):
    return tuple(
        (-1) ** i * det([r[:i] + r[i + 1 :] for r in rows])
        for i in range(len(rows) + 1)
    )


def pair(v, p):
    return sum(x * y for x, y in zip(v, p))


def off(p, o):
    return tuple(x - y for x, y in zip(p, o))


@lru_cache(None)
def volume(points):
    # Return d! Euclidean volume in the integer lattice.
    n = len(points[0])
    if len(points) <= n:
        return 0
    if len(points) == n + 1:
        return abs(det([off(x, points[0]) for x in points[1:]]))
    simplex = [0]
    vec = []
    for i, p in enumerate(points[1:], 1):
        a = off(p, points[0])
        if any(
            det([tuple(r[j] for j in cols) for r in vec + [a]])
            for cols in itertools.combinations(range(n), len(vec) + 1)
        ):
            vec.append(a)
            simplex.append(i)
            if len(simplex) > n:
                break
    if len(simplex) <= n:
        return 0
    center = tuple(sum(points[i][j] for i in simplex) for j in range(n))
    facets = {}

    def install(ky):
        o = points[ky[0]]
        a = plane([off(points[i], o) for i in ky[1:]])
        t = pair(a, o)
        d = pair(a, center) - t * (n + 1)
        assert d
        if d > 0:
            a = tuple(-x for x in a)
            t = -t
        facets[ky] = (a, t)

    for ky in itertools.combinations(simplex, n):
        install(ky)
    for j, p in enumerate(points):
        if j in simplex:
            continue
        lit = [ky for ky, (a, b) in facets.items() if pair(a, p) > b]
        rim = set()
        for ky in lit:
            del facets[ky]
            for i in range(n):
                rim.symmetric_difference_update([ky[:i] + ky[i + 1 :]])
        for ky in rim:
            install(tuple(sorted((*ky, j))))
    return sum(abs(pair(a, points[0]) - t) for a, t in facets.values())


def hull(points):
    scale = math.lcm(*(F(row[-1]).denominator for row in points))
    q = [tuple(map(int, row[:-1])) + (int(scale * row[-1]),) for row in points]

    def vproj(ix):
        return volume(tuple(sorted({q[i][:-1] for i in ix})))

    vv = vproj(range(len(q)))
    if not vv:
        return
    pts = np.array(q, dtype=float)
    if np.linalg.matrix_rank(pts[1:] - pts[0]) < pts.shape[1]:
        rn = np.linalg.lstsq(
            np.c_[pts[:, :-1], np.ones(len(pts))], -pts[:, -1], rcond=None
        )[0]
        ns = [rn[:-1]]
    else:
        H = ConvexHull(pts)
        ns = [-n[:-2] / abs(n[-2]) for n in H.equations if n[-2] < -1e-8]
    seen = set()
    total = 0
    for n in ns:
        v = tuple(F(float(t)).limit_denominator(10000) for t in n)
        if v in seen:
            continue
        seen.add(v)
        k = math.lcm(*(t.denominator for t in v))
        a = tuple(int(t * k) for t in v) + (k,)
        vals = [pair(p, a) for p in q]
        mn = min(vals)
        vi = [i for i, b0 in enumerate(vals) if b0 == mn]
        count = vproj(vi)
        if count:
            total += count
            yield tuple(t / scale for t in v), [points[i] for i in vi]
    assert total == vv, (total, vv, len(points))


def group(d, kend):
    # combine equal exponents, then prune points dominated at the same outside weights
    gr = defaultdict(set)
    for ky, terms in d.items():
        e0 = weights[ky][: 2 + kend]
        for i, j in terms:
            gr[e0 + (j, i)].add(ky)
    dom = defaultdict(list)
    for a in gr:
        dom[a[:-1]].append(a[-1])
    return {k + (min(v),): gr[k + (min(v),)] for k, v in dom.items()}


def fan(gr, kend, pos=False):
    for v, face in hull(list(gr)):
        if pos and v[-1] <= 0:
            continue
        if kend and v[2] <= 0:
            continue
        if not kend and any(r.denominator % 2 == 0 for r in v):
            continue
        sets = set()
        for key in face:
            sets.update(gr[key])
        if not set.intersection(*map(set, sets)):
            yield v, sets


watch = []


def candidates(gr, kend, root, tr, sg, field):
    for v, sets in fan(gr, kend, not root):
        print(
            "candidate",
            sg,
            kend,
            [(str(t), str(c)) for t, c in tr],
            tuple(map(str, v)),
            len(sets),
            "".join(names[i] for i in sorted(set.union(*map(set, sets)))),
            flush=True,
        )
        level = min(sum(a * b for a, b in zip(v, k)) + k[-1] for k in gr)
        watch.append((sg, kend, tr, v, sets, level, field))


def tree(sg, kend, D, base=None, tr=(), height=None):
    root = not tr
    if root:
        height = {ky: F(sg * weights[ky][3]) for ky in idx}
    keysets = {ky: [(i, n) for i, n in kk if i in D] for ky, kk in idx.items()}
    data = {ky: {} for ky in idx}
    segs = changes(D, not root)

    def support(t):
        af = {i: min((a + k * t, k) for a, k in f) for i, f in D.items()}
        return {
            ky: (
                height[ky] + sum(af[i][0] * n for i, n in ks),
                sum(af[i][1] * n for i, n in ks),
            )
            for ky, ks in keysets.items()
        }

    for t in sorted(segs):
        if not kend and t.denominator % 2 == 0:
            continue
        sup = support(t)
        vals = {ky: v for ky, (v, k) in sup.items()}
        vv = defaultdict(list)
        for ky, v in vals.items():
            vv[weights[ky][: 2 + kend]].append((v, ky))
        active = [
            (e0, [ky for v, ky in terms if v == min(terms)[0]])
            for e0, terms in vv.items()
        ]

        # Avoid roots of irrelevant factors.
        def possible(ap, active=active):
            return [
                key
                for key, a0 in active
                if all(any(i in ap for i, n in keysets[ky]) for ky in a0)
            ]

        if not possible(segs[t]):
            continue
        for c, cluster in splitroot(D, t, segs[t], base).items():
            ids = {i for i, n in cluster}
            brs = possible(ids)
            if not brs:
                continue
            co, m = newbase(c, base)
            newtr = tr + ((t, co),)
            if len(cluster) == 1 and cluster[0][1] == 1:
                before = len(watch)
                k = cluster[0][0]
                d = {ky: {(v, dict(idx[ky]).get(k, 0)): 1} for ky, v in vals.items()}
                candidates(group(d, kend), kend, False, newtr, sg, m)
                if len(watch) > before:
                    hnew = shift(D[k], t, co, m)
                    low = min(a for a, b in hnew)
                    for item in watch[before:]:
                        assert all(a > low + item[3][-1] for a, b in hnew if b == 0)
                continue
            nxt = {i: shift(D[i], t, co, m) for i in ids}
            h1 = {
                ky: v
                - sum(min(a for a, k in nxt[i]) * n for i, n in keysets[ky] if i in ids)
                for ky, v in vals.items()
            }
            tree(sg, kend, nxt, m, newtr, h1)
    for t in sorted(set(segs) | {(min(segs) - 1 if root and segs else F(0))}):
        for ky, (v, k) in support(t).items():
            data[ky][v - k * t, k] = 1
    candidates(group(data, kend), kend, root, tr, sg, base)


def angular(sg, kend, tr, v, sets, level, field):
    if sg == -1 and not tr and not kend:
        assert all(len(set(k) & {7, 8, 9, 10}) == 3 for k in sets)
        return "tail rank three"
    gs = {}
    h = F(0)
    for exponent, c0 in [*tr, (v[-1], Z)]:
        h += exponent
        gs[h] = c0
    mx = max(int(j) for ky in sets for i, j in dets[ky])
    pw = [{F(0): s.S.One}]
    for k in range(mx):
        q = defaultdict(int)
        for i, u0 in pw[-1].items():
            for j, b0 in gs.items():
                q[i + j] += u0 * b0
        pw.append(q)

    def reduce(a):
        return s.rem(s.expand(a), field, Y) if field is not None else s.expand(a)

    brackets = {}
    for ky in sets:
        b, r, k, t = weights[ky]
        deg = level - (v[0] * b + v[1] * r + sg * t + (v[2] * k if kend else 0))
        f0 = reduce(
            sum(
                co * pw[int(j)].get(deg - sg * int(i), 0)
                for (i, j), co in dets[ky].items()
            )
        )
        if f0:
            brackets[ky] = f0
    if sg == -1 and kend:
        # The leading row P - V must be zero. Check by wedging with all Pluecker minors.
        target = {5: 1, 9: -1}
        assert brackets
        for keys in itertools.combinations(range(11), 5):
            eq = sum(
                (-1) ** k * target.get(i, 0) * brackets.get(keys[:k] + keys[k + 1 :], 0)
                for k, i in enumerate(keys)
            )
            assert not reduce(eq)
        return "P=V"
    pivots = [ky for ky, h in brackets.items() if len(s.Poly(h, Z).terms()) == 1]
    assert pivots
    piv = min(pivots, key=lambda k: len(str(brackets[k])))
    dn = brackets[piv]
    (((j,), nm),) = s.Poly(dn, Z).terms()
    inv = s.invert(nm, field, Y) if field is not None else 1 / nm

    def entry(key):
        a0 = brackets.get(tuple(sorted(key)), 0)
        if not a0:
            return 0
        sign = (-1) ** sum(int(i > j) for k, i in enumerate(key) for j in key[k + 1 :])
        return s.factor(sign * reduce(a0 * inv) / Z**j)

    mat = s.Matrix(
        [[entry(piv[:i] + (k,) + piv[i + 1 :]) for k in range(11)] for i in range(4)]
    )
    if kend and sg == 1:
        # Three rows do not see the angular g coefficient or A,B,C.
        # Eliminate X by a row operation. Two independent Y3-only rows remain.
        lc = s.Matrix(
            [
                list(row)
                for row in mat.tolist()
                if not any(v.has(Z) for v in row) and all(a == 0 for a in row[1:4])
            ]
        )
        assert lc.rows >= 3 and lc.rank() == lc.rows
        return "rank two"
    if sg == -1 and tr[0][1] == Y:
        assert field == Y**3 - 3 * Y**2 - Y / 3 - s.Rational(1, 3)
        lc = mat[1:, :]
        assert not lc.has(Z)
        assert lc[:, 1:7] == s.zeros(3, 6)
        assert lc[:, [7, 9, 10]] == s.eye(3)
        return "three tail rows"
    if sg == -1:
        assert tr == ((F(-1), -s.Rational(1, 2)),)
        rowset = [
            {0: 1, 4: 2 * Z / 25, 5: s.Rational(3, 40)},
            {1: 1, 4: -4 * Z / 3, 5: -s.Rational(5, 4)},
            {4: -s.Rational(16, 3), 7: 1},
            {4: 32 * Z / 15, 8: 1},
        ]
        flag = "negative half"
    elif not tr:
        rowset = [
            {0: 24 * Z**2, 1: 1},
            {0: -64 * Z**3, 5: 1},
            {2: 2 * Z, 4: 1 / (2 * Z), 6: 1},
            {4: -8, 7: 1},
        ]
        flag = "large g"
    else:
        assert tr == ((F(0), Y),)
        assert field == Y**3 - s.Rational(7, 16) * Y**2 + Y / 16 - s.Rational(1, 384)
        A = (408 * Y**2 - 264 * Y + 47) / 6
        assert not s.rem(A**2 - 64 * (2 * Y - 1) ** 6, field, Y)
        assert s.discriminant(field, Y) < 0
        rowset = [
            {0: 6 * (2 * Y - 1) ** 2, 1: 1},
            {
                2: (2088 * Y**2 - 1064 * Y + 129) / (96 * Z),
                4: 1,
                6: (216 * Y**2 - 72 * Y + 7) / (12 * Z),
            },
            {0: A, 5: 1},
            {
                2: -(552 * Y**2 - 328 * Y + 45) / (12 * Z),
                6: -2 * (1656 * Y**2 - 534 * Y + 49) / (51 * Z),
                7: 1,
            },
        ]
        flag = "small cubic"
    check = s.Matrix([[r.get(j, 0) for j in range(11)] for r in rowset])
    assert (mat - check).applyfunc(s.cancel) == s.zeros(4, 11)
    return flag


for ke in (False, True):
    for sg in (-1, 1):
        tree(sg, ke, initial(sg))

from collections import Counter

assert len(watch) == 15
counts = Counter(angular(*case) for case in watch)
assert counts == Counter(
    {
        "negative half": 1,
        "small cubic": 1,
        "large g": 1,
        "tail rank three": 1,
        "three tail rows": 1,
        "rank two": 5,
        "P=V": 5,
    }
)
print("angular cases checked", counts)
