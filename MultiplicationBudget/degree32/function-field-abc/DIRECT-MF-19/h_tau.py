"""Both axes of the tau-dominant layer, including all real slope ratios."""

from math import comb, lcm

import h_transverse as ht
import sympy as sp
from h_half import Q, coeff, det, x, y
from h_mix_finite import basis, cofactors, positive
from h_zero import P, U, W, d, leading_matrix, r, theta
from radial_six import upstream

if not __debug__:
    raise RuntimeError("Enable assertions.")

V0, V1, R = sp.symbols("V0 V1 R")
xA, xB = sp.symbols("xA xB")
G = 1 - r / 2 + d * (4 - 3 * r) / 8


def axis(old, use_p):
    import a_shift_high as sh

    x, y = sh.S[14], sh.S[13]
    args = list(sh.ctx.gens())
    # New slots 5,6,14,16,17,18 are q,p,b*,Dp,Dq,T.
    args[5], args[6] = (y - sh.b) / 4, (x - sh.a) / 4
    args[18] += 3 * (x * y - sh.a * sh.b) / 4
    args[16] = 2 * sh.S[9] + 3 * sh.S[12] * y / 4 - 3 * y * x**2 / 32
    args[17] = 2 * sh.S[10] + 3 * sh.S[12] * x / 4 + 3 * y**2 / 8 - 7 * x**3 / 32
    args[14] += (
        args[17] * y / 2
        - 3 * sh.S[12] * x * y / 8
        - y**3 / 8
        + y * x**3 / 32
        + x * args[16] / 2
    )
    cut = {i: 0 for i in (5, 6, 18)}
    m = sh.M.compose(*args)
    m0 = m.subs(cut)
    mp = m.derivative(6).subs(cut)
    mq = m.derivative(5).subs(cut)
    # Slots 10,12,13 are now M0,mp,mq.
    sub = list(sh.ctx.gens())
    sub[12] = 5 * sh.S[5] - 4 * mp
    sub[13] = 5 * sh.S[6] - 4 * mq
    sub[10] = (2 * sh.S[3] - m0).compose(*sub)
    assert [f.compose(*sub) for f in (m0, mp, mq)] == list(sh.ctx.gens()[10:11]) + list(
        sh.ctx.gens()[12:14]
    )

    rows = sh.ee.copy()
    rows[4] = sh.mix
    if use_p:
        rows[6] += 2 * sh.p * sh.ee[4] + (sh.p - sh.a) * sh.ee[5]
        rows[1], rows[2] = rows[2], rows[1]
    else:
        rows[6] = sh.twin + 2 * sh.q * sh.ee[4] + (sh.q + sh.b) * sh.ee[5]
    rows.extend([sh.B, sh.L, sh.L - sh.q * sh.u - sh.p * sh.w])
    rows = [f.compose(*args).compose(*sub) for f in rows]
    k, u, w, ell, g, q, p = sh.ctx.gens()[:7]
    if use_p:
        rows[5] += k * u * y * x * rows[2] / 4
        rows[6] -= k * u * y * (x**2 / 32 - 5 * p * x / 16) * rows[2]
        wt = [6, 7, 2, 9, 18, -7, -2]
        vec = [2, 3, 2, 3, 6, -1, 0]
    else:
        rows[4] -= k * w * y * rows[2]
        rows[5] += k * w * y * rows[2]
        rows[6] -= k * w * (5 * q * y / 4 - y**2 / 8 - x**3 / 32) * rows[2]
        wt = [6, 2, 7, 9, 18, -2, -7]
        vec = [2, 2, 3, 3, 6, 0, -1]
    wt += [0] * 28
    wt[18], wt[14], wt[16 if use_p else 17] = -9, -6, -4
    wt[10], wt[12 if use_p else 13] = -3, -1
    tops = []
    for i, f in enumerate(rows):
        n = [5, 8, 9, 8, 14, 14, 14, 0, 2, 2][i]
        degree = [9, 20, 25, 18, 36, 36, 34, -6, 0, 0][i]
        parts = {}
        for e, c in f.to_dict().items():
            b = list(map(int, e))
            z = (
                n
                - sum(a * h for a, h in zip(b, vec))
                + b[18]
                - b[10]
                - b[12 if use_p else 13]
                - 2 * b[34]
            )
            m = degree - sum(a * h for a, h in zip(b, wt))
            assert m >= z >= 0 and (m - z) % 2 == 0, (i, z, m, b)
            if m == 0:
                assert z == 0
                assert not b[17 if use_p else 16]
                parts[e] = c
        tops.append(old.gg.symbols(sh.ctx.from_dict(parts)))

    k, u, w, ell, g, q, p = old.names[:7]
    if use_p:
        q, p, w, u = p, q, u, w
    a = old.names[20] if use_p else sp.Integer(-4)
    values = {
        ell: 1,
        w: U,
        u: k * a * U**2 * W,
        q: r * U,
        p: k * a * U**2 * P,
        old.names[18]: k * a * U**3 * theta,
        old.names[14]: a * U**3 * (xB - r * xA - r**3 / 32),
        old.names[16 if use_p else 17]: a * U**2 * (xA + 3 * r**2 / 64),
        old.names[10]: a * U**3 * V0 / k,
        old.names[12 if use_p else 13]: a * U**2 * V1 / k,
        old.names[34]: k * a * U**3 * R,
    }
    assert sp.cancel(tops[2].subs(values) - 2 * U * (g - G.subs(d, k**3))) == 0
    L = theta - xB / 2 - R / 2
    for f, goal in zip(
        tops[7:],
        [a * U**3 * xB, k * a * U**3 * L, k * a * U**3 * (L - r * W - P)],
    ):
        assert sp.cancel(f.subs(values) - goal) == 0
    values[g] = G
    eqs = []
    for i, j in enumerate([3, 2, 1, 3, 3, 3, 4]):
        if i != 2:
            b = sp.Poly(sp.cancel(tops[i].subs(values) / (k * a * U**j)), k)
            assert all(e % 3 == 0 for (e,) in b.monoms())
            eqs.append(sum(v * d ** (e // 3) for (e,), v in b.terms()))
    m, b = sp.linear_eq_to_matrix(eqs, [theta, P, W, xA, xB, V0, V1, R])
    return m.row_join(-b).applyfunc(sp.expand)


def initial(old):
    m = axis(old, False)
    mp = axis(old, True)
    mp[3, :] -= r * G * m[1, :] + m[4, :]
    mp[4, :] *= -1
    assert (m - mp).applyfunc(sp.expand) == sp.zeros(6, 9)
    base = leading_matrix(old)
    full = ht.initial(old)
    trial = base[:, :5].row_join(full[:, 3:6]).row_join(base[:, 5:])
    assert (trial - m).applyfunc(sp.expand) == sp.zeros(6, 9)
    print("Nine columns, both axes and both powers checked.", flush=True)
    return m.extract(range(6), [0, 1, 2, 3, 4, 7, 8])


def gates(mat):
    t, p, w, a, b, z, g = cofactors(mat)
    D = a + 3 * y**2 * g / 64
    E = b - y * a - y**3 * g / 32
    h = y * p - 4 * t / 3
    ell = t - (b + z) / 2
    m = ell - y * w - p
    hp = 2 * w * t + 2 * m * (y * w + p) + 3 * m**2
    hl = 2 * w * t + m * ell
    return [D, E, h, z, g, w, m, hp, hl]


def compact(f, e):
    """Return s^e f(4+j*s,-1/s), clearing the denominator exactly."""
    k = max(int(f.degrees()[1]), e)
    v = sum(
        c * (4 + y * x) ** int(i) * (-1) ** int(j) * x ** (k - int(j))
        for (i, j), c in f.terms()
    )
    q, rem = divmod(v, x ** (k - e))
    assert not rem
    return q


def angular(fs, inf=False):
    if inf:
        fs = [compact(f, n) for f, n in zip(fs, [8, 9, 7, 8, 6, 5, 6, 12, 12])]
    D, E, h, z, g = fs[:5]

    def row(f, n, k):
        return [f.derivative(i) * g - k * f * g.derivative(i) for i in range(2)] + [
            n * f
        ]

    d0 = (4 + x * y) * x**5 if inf else x
    a = det([row(D, 2, 1), row(E, 3, 1), row(d0 * h**2 * z, 9, 3)])
    a, rem = divmod(a, h * g * (x**5 if inf else 1))
    assert not rem
    if inf:
        assert D.subs({0: 0}) == -48 * y
        assert E.subs({0: 0}) == -32 * y
        assert g.subs({0: 0}) == -1024 * y
    return fs + [a]


def poscorner(f, box):
    a, b, c, h = box
    vals = basis(f.nrows() - 1, a, b) * f * basis(f.ncols() - 1, c, h).transpose()
    return vals[0, 0] == 0 and all(v > 0 for v in vals.entries()[1:])


def amplitude(signs):
    """A rational Bernstein enclosure for each factor of the amplitude cut."""

    def enclose(f):
        p = coeff(f)
        den = lcm(*(int(c.q) for c in f.coeffs()))
        n, m = p.nrows() - 1, p.ncols() - 1
        weights = [
            den * comb(n, i) * comb(m, j) for i in range(n + 1) for j in range(m + 1)
        ]

        def bound(box, take):
            a, b, c, h = box
            mat = basis(n, a, b) * p * basis(m, c, h).transpose()
            return max(0, take(Q(t, v) for t, v in zip(mat.entries(), weights)))

        return bound

    X, H, Z, G = [enclose(signs[i]) for i in (0, 2, 3, 4)]

    def sides(box, high):
        xlim, olim = (max, min) if high else (min, max)
        delta = Q(box[0 if high else 1], 10**6)
        rhs = G(box, olim) ** 3 * delta**2 * H(box, olim) ** 4 * Z(box, olim) ** 2
        return (4 * X(box, xlim)) ** 9 - rhs

    return sides


def verify(fs, box, signs, cut, seed):
    inf = cut == 5
    ps = [p.compose(x / 10**6, (y - 16 * x if inf else y) / 10**6) for p in fs]
    assert len(signs) == len(ps) == 10 and set(signs) <= {"+", "-"}
    ss = [p if s == "+" else -p for p, s in zip(ps, signs)]
    X, Y, _, V, G = ss[:5]
    cond = ss[:5]
    if cut in (1, 2, 3, 4):
        ratio = Y**2 * G - 104 * X**3
        cond.append(-ratio if cut == 1 else ratio)
    if cut in (2, 4):
        ratio = Y**2 * G - 220 * X**3
        cond.append(ratio if cut == 2 else -ratio)
    if cut in (3, 4):
        amp = amplitude(ss)
    if inf:
        side, rem = divmod((-V).subs({1: box[2]}), x)
        assert not rem
        side = coeff(side)

    a = list(map(coeff, cond))
    b = list(map(coeff, ss[4:]))
    z, t = seed
    pt = (z, z, t, t)
    assert box[0] < z < box[1] and box[2] < t < box[3]
    assert all(positive(f, pt) for f in a + b)
    if cut == 3:
        assert amp(pt, True) < 0
    if cut == 4:
        assert amp(pt, False) > 0

    def visit(B):
        if any(positive(-f, B) for f in a):
            return 1
        u, v, l, h = B
        if (
            inf
            and u == 0
            and l == box[2]
            and v < box[1]
            and h < box[3]
            and all(positive(f, B) for f in b[:-2])
            and all(poscorner(f, B) for f in b[-2:])
            and positive(side, (0, v, 0, 1))
        ):
            return 1
        inside = all(i != j or (inf and k == 0) for k, (i, j) in enumerate(zip(B, box)))
        if inside and all(positive(f, B) for f in b):
            return 1
        if (cut == 3 and amp(B, False) > 0) or (cut == 4 and amp(B, True) < 0):
            return 1
        assert v - u > 1 and h - l > 1, B
        e, t = (u + v) // 2, (l + h) // 2
        return sum(
            visit((i, j, w, z))
            for i, j in [(u, e), (e, v)]
            for w, z in [(l, t), (t, h)]
        )

    return visit(box)


CASES = [
    ((51000000, 61000000, 1440000, 1485000), "---+++----", 0, (57280000, 1461230)),
    ((52500000, 61000000, 1440000, 1485000), "-+-+++----", 1, (57237000, 1458700)),
    ((6000000, 7300000, -3600000, -2200000), "-++-------", 0, (6600000, -2850000)),
    ((5500000, 7500000, -2800000, -280000), "+-+-------", 2, (6000000, -2350000)),
    ((5500000, 7500000, -2800000, -280000), "+-+-------", 3, (6400000, -2200000)),
    ((43000000, 72000000, 828000, 834000), "-+-+++-+++", 4, (60000000, 832000)),
    ((0, 450000, 8000000, 15000000), "--+------+", 5, (200000, 10200000)),
]


if __name__ == "__main__":
    fs = gates(initial(upstream()))
    small, large = angular(fs), angular(fs, True)
    for case in CASES:
        leaves = verify(large if case[2] == 5 else small, *case)
        print(case[1], case[2], leaves, flush=True)
