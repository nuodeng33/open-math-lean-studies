"""Mixed H directions at M=0. Exact weight, projection and degree checks."""

import h_half as hf
import h_transverse as ht
import sympy as sp
from h_zero import P, U, W, d, r, theta
from radial_six import upstream

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

V0, V1, A, C = sp.symbols("V0 V1 A C")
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
    cut = {i: 0 for i in (5, 6, 14, 16, 17, 18)}
    m = sh.M.compose(*args)
    m0 = m.subs(cut)
    mp = m.derivative(6).subs(cut)
    mq = m.derivative(5).subs(cut)
    hh = [sh.one]
    for i in range(1, 14):
        val = args[23 - i].subs(cut) if i > 1 else sh.zero
        hh.append((val - sum((hh[j] * hh[i - j] for j in range(1, i)), sh.zero)) / 2)
    assert hh[9] == sh.zero and 2 * mp == hh[11] and 2 * mq == hh[10]
    assert m0 == 2 * hh[13] + (x * hh[11] + y * hh[10]) / 2
    slope, other = (16, 17) if use_p else (17, 16)
    shifted = m.subs({i: 0 for i in (5, 6, 14, slope, 18)})
    if use_p:
        assert shifted - m0 == -sh.S[10] * y * x**2 / 32
    else:
        assert shifted - m0 == sh.S[9] * (y**2 / 8 + x**3 / 32)
    # Slots 10,12,13 are now M,mp,mq.
    sub = list(sh.ctx.gens())
    sub[12] = 5 * sh.S[5] - 4 * mp
    sub[13] = 5 * sh.S[6] - 4 * mq
    sub[10] = (2 * sh.S[3] - shifted).compose(*sub)
    assert [f.compose(*sub) for f in (shifted, mp, mq)] == list(
        sh.ctx.gens()[10:11]
    ) + list(sh.ctx.gens()[12:14])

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
        wt = [4, 5, 2, 6, 12, -4, -1]
        vec = [2, 3, 2, 3, 6, -1, 0]
    else:
        rows[4] -= k * w * y * rows[2]
        rows[5] += k * w * y * rows[2]
        rows[6] -= k * w * (5 * q * y / 4 - y**2 / 8 - x**3 / 32) * rows[2]
        wt = [4, 2, 5, 6, 12, -1, -4]
        vec = [2, 2, 3, 3, 6, 0, -1]
    wt += [0] * 28
    wt[18], wt[14], wt[slope], wt[10] = -5, -3, -2, -1
    tops = []
    for i, f in enumerate(rows):
        n = [5, 8, 9, 8, 14, 14, 14, 0, 2, 2][i]
        degree = [7, 14, 17, 13, 25, 25, 24, -3, 1, 1][i]
        parts = {}
        for e, c in f.to_dict().items():
            b = list(map(int, e))
            z = (
                n
                - sum(a * h for a, h in zip(b, vec))
                + b[18]
                - b[10]
                - b[12 if use_p else 13]
            )
            m = degree - sum(a * h for a, h in zip(b, wt))
            assert m >= 0, (i, z, m, b, c)
            if m == 0 and b[other] == 0:
                assert z == 0, (i, z, b, c)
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
        old.names[10]: a * U**3 * V0 / k,
        old.names[12 if use_p else 13]: a * U**2 * V1 / k,
        old.names[14]: a * U**3 * (C - r * A - r**3 / 32),
        old.names[slope]: a * U**2 * (A + 3 * r**2 / 64),
    }
    assert sp.cancel(tops[2].subs(values) - 2 * U * (g - G.subs(d, k**3))) == 0
    L = theta - C / 2
    for f, goal in zip(
        tops[7:],
        [a * U**3 * C, k * a * U**3 * L, k * a * U**3 * (L - r * W - P)],
    ):
        assert sp.cancel(f.subs(values) - goal) == 0
    values[g] = G
    eqs = []
    for i, j in enumerate([3, 2, 1, 3, 3, 3, 4]):
        if i != 2:
            b = sp.Poly(sp.cancel(tops[i].subs(values) / (k * a * U**j)), k)
            assert all(e % 3 == 0 for (e,) in b.monoms())
            eqs.append(sum(v * d ** (e // 3) for (e,), v in b.terms()))
    m, b = sp.linear_eq_to_matrix(eqs, [theta, P, W, A, C, V0, V1])
    return m.row_join(-b).applyfunc(sp.expand)


def mixed_matrix():
    old = upstream()
    mat = axis(old, False)
    mp = axis(old, True)
    mp[3, :] -= r * G * mat[1, :] + mat[4, :]
    mp[4, :] *= -1
    assert (mat - mp).applyfunc(sp.expand) == sp.zeros(6, 8)
    core = hf.initial(old)
    ext = core[:, :6].row_join(ht.axis(old, False)[:, 4]).row_join(core[:, 6])
    assert (mat - ext).applyfunc(sp.expand) == sp.zeros(6, 8)
    print("Both mixed initial matrices checked.")
    return mat


def affine(mat):
    # With free V1=v the numerator columns are f+vg over a fixed G.
    def minors(j):
        m = mat[:, :6].row_join(mat[:, j])
        return [
            hf.from_sp(
                (-1) ** i
                * m[:, [k for k in range(7) if k != i]].det(method="domain-ge")
            )
            for i in range(7)
        ]

    def forms(cols, G):
        t, p, w, a, c, v, _ = cols
        return (
            a + 3 * hf.y**2 * G / 64,
            c - hf.y * a - hf.y**3 * G / 32,
            v,
            hf.y * p - 4 * t / 3,
            w,
        )

    f, g = minors(7), minors(6)
    G = f[6]
    assert g[6] == G
    assert all(hf.polynomials(mat[:, :6].row_join(mat[:, 7])))
    return G, forms(f, G), forms(g, 0)


def verify(polys, eps, left, right, low, high, extra=False, fourth=False):
    G, f, g = polys
    D, E, V, H, W = f
    d1, e1, v1, h1, w1 = g
    p, _, q, s, z = [(i * e1 - j * E) / G for i, j in zip(f, g)]

    def coeff(poly):
        if eps == 1:
            poly = poly.compose(hf.x, hf.y - hf.x / 25)
        return hf.coeff(poly)

    def prove(box, goal, depth=0):
        if goal(box):
            return 1
        assert depth < 45, box
        a, b, c, e = box
        if (not depth % 2 or c == e) and a < b:
            k = (a + b) // 2
            assert a < k < b
            sub = [(a, k, c, e), (k, b, c, e)]
        else:
            k = (c + e) // 2
            assert c < k < e
            sub = [(a, b, c, k), (a, b, k, e)]
        return sum(prove(part, goal, depth + 1) for part in sub)

    # Inputs use the grid 1/10000. Subdivision uses a finer grid.
    a, b, c, e = box = tuple(k * 10**6 for k in (left, right, low, high))
    signs = [eps * G, eps * e1, -eps * d1, -eps * h1, -w1, eps * z]
    outside = [E, s]
    if fourth:
        assert eps == -1
        signs = [-G, d1]
        q = -(V * d1 - D * v1) / G
        s = (H * d1 - D * h1) / G
        z = (W * d1 - D * w1) / G
    elif extra:
        assert eps == 1
        signs.append(-v1)
        outside.extend([-D, -V, (D * h1 - d1 * H) / G, (V * h1 - v1 * H) / G])
    else:
        outside.append(p)
    pos = hf.positive
    assert all(pos(coeff(t), box) for t in signs)
    sides = [(a, b, c, c), (a, b, e, e), (a, a, c, e), (b, b, c, e)]
    exc = list(map(coeff, outside))
    if not fourth:
        assert all(prove(side, lambda z: any(pos(t, z) for t in exc)) for side in sides)

    E, p, q, s = map(coeff, (E, p, q, s))
    prove(sides[0], lambda z: pos(-eps * p, z))
    prove(sides[1], lambda z: pos(eps * p, z))
    for side, sign in zip(sides[2:], [1, -1]):
        prove(side, lambda z, sign=sign: any(pos(t, z) for t in (p, -p, sign * q)))

    if fourth:
        D, H, W, wd = map(coeff, (D, H, W, z))

        def excluded(z):
            return pos(-D, z) or (pos(E, z) and pos(p, z)) or (pos(H, z) and pos(-s, z))

        for side in sides:
            prove(side, excluded)
        prove(box, lambda z: excluded(z) or (pos(-W, z) and pos(wd, z)))
        E, s = -D, -s

    def center(z):
        return any(pos(t, z) for t in (p, -p, q, -q)) or (pos(-E, z) and pos(-s, z))

    print("Box", left, "passed with", prove(box, center), "center leaves.")


if __name__ == "__main__":
    polys = affine(mixed_matrix())
    hf.scale = 10**10
    hf.basis.cache_clear()
    verify(polys, 1, 155400, 166500, 11647, 11678)
    verify(polys, -1, 420000, 1800000, 8100, 8500)
    verify(polys, 1, 145000, 158000, 11655, 11765, extra=True)
    verify(polys, -1, 150000, 1250000, 8000, 8450, fourth=True)
