"""Two axes at the exceptional H=0 centre. All polynomial checks are exact."""

import sympy as sp
from h_zero import P, U, W, d, leading_matrix, r, sign, theta
from radial_six import upstream

V0, V1, R = sp.symbols("V0 V1 R")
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
    wt[18], wt[14], wt[16], wt[17] = -9, -6, -4, -4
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
            assert min(z, m) >= 0, (i, z, m)
            if m == 0:
                assert z == 0
                if not (b[14] + b[16] + b[17]):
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
        old.names[34]: k * a * U**3 * R,
    }
    assert sp.cancel(tops[2].subs(values) - 2 * U * (g - G.subs(d, k**3))) == 0
    L = theta + r**3 / 128 - R / 2
    for f, goal in zip(
        tops[7:],
        [-a * U**3 * r**3 / 64, k * a * U**3 * L, k * a * U**3 * (L - r * W - P)],
    ):
        assert sp.cancel(f.subs(values) - goal) == 0
    values[g] = G
    eqs = []
    for i, j in enumerate([3, 2, 1, 3, 3, 3, 4]):
        if i != 2:
            b = sp.Poly(sp.cancel(tops[i].subs(values) / (k * a * U**j)), k)
            assert all(e % 3 == 0 for (e,) in b.monoms())
            eqs.append(sum(v * d ** (e // 3) for (e,), v in b.terms()))
    m, b = sp.linear_eq_to_matrix(eqs, [theta, P, W, V0, V1, R])
    return m.row_join(-b).applyfunc(sp.expand)


def initial(old):
    m = axis(old, False)
    mp = axis(old, True)
    mp[3, :] -= r * G * m[1, :] + m[4, :]
    mp[4, :] *= -1
    assert (m - mp).applyfunc(sp.expand) == sp.zeros(6, 7)
    base = leading_matrix(old)
    bare = base[:, 0:3].row_join(
        base[:, 5] - 3 * r**2 * base[:, 3] / 64 - r**3 * base[:, 4] / 64
    )
    assert (m.extract(range(6), [0, 1, 2, 6]) - bare).applyfunc(sp.expand) == sp.zeros(
        6, 4
    )
    print("Both simultaneous initial matrices and the three gate rows checked.")
    return m


def poly(g):
    return sp.Poly(g, d, r, domain=sp.QQ)


def kernel(m):
    return [
        poly((-1) ** j * m.minor_submatrix(0, j).det(method="domain-ge"))
        for j in range(m.cols)
    ]


def mixed(mat, large):
    m = mat.extract(range(6), [0, 1, 2, 3, 4, 6])
    z = r - d / 25 if large else r
    m = m.subs(r, z)
    t, p, w, A, B, u = cs = kernel(m)
    z = poly(z)
    f = sum(cs[i] * poly(m[0, i]) for i in range(6))

    def D(a):
        return f.diff(r) * a.diff(d) - f.diff(d) * a.diff(r)

    h = z * p - 4 * t / 3
    L = t + z**3 * u / 128
    M = L - z * w - p
    jp = 2 * w * t + 2 * M * (z * w + p) + 3 * M**2
    jl = 2 * w * t + M * L
    jac = u * ((D(h) * B + 6 * h * D(B)) * A - 5 * h * B * D(A)) - 2 * h * A * B * D(u)

    def locate(dx, rx):
        assert [sign(f, dx, (y, y)) for y in rx] == [1, -1]

    def cut(dx, rx, expected):
        locate(dx, rx)
        assert [sign(v, dx, rx) for v in (f.diff(r), u, w, M, jp, jl, jac)] == expected

    def endpoint(x, lo, hi, expected):
        dx = (x, x)
        rx = (lo, hi)
        locate(dx, rx)
        assert [sign(v, dx, rx) for v in (h, A, B)] == expected

    if large:
        cut((15540000, 16320000), (1165500, 1166700), [-1, 1, 1, -1, 1, 1, 1])
        endpoint(15540000, 1166565, 1166567, [1, 1, 1])
        endpoint(15650000, 1166150, 1166190, [-1, 1, 1])
        endpoint(15800000, 1165760, 1165900, [-1, -1, 1])
        endpoint(16320000, 1165940, 1165950, [-1, -1, -1])
        for i, dx, rx, sg in [
            (B, (15540000, 15650000), (1166100, 1166700), 1),
            (B, (15650000, 15800000), (1165700, 1166200), 1),
            (A, (15800000, 16320000), (1165500, 1166100), -1),
            (h, (15650000, 15800000), (1165700, 1166200), -1),
            (h, (15800000, 16320000), (1165500, 1166100), -1),
        ]:
            locate(dx, rx)
            assert sign(i, dx, rx) == sg
    else:
        cut((214400, 214500), (2170190, 2170220), [-1, -1, 1, -1, -1, -1, -1])
        endpoint(214400, 2170190, 2170220, [1, -1, -1])
        endpoint(214500, 2170190, 2170220, [1, -1, 1])
        for a, sg in [(h, 1), (A, -1)]:
            assert sign(a, (214400, 214500), (2170190, 2170220)) == sg
    print("Mixed profile checked:", "main arc" if large else "other zero endpoint")


def tau(mat):
    m = mat.extract(range(6), [0, 1, 2, 5, 6])
    t, p, w, c, a = cs = kernel(m.extract([4, 0, 1, 2, 3], range(5)))
    f, g = [sum(cs[i] * poly(m[j, i]) for i in range(5)) for j in [4, 5]]
    det = f.diff(d) * g.diff(r) - g.diff(d) * f.diff(r)
    h = poly(r) * p - 4 * t / 3
    L = t + poly(r**3 / 128) * a - c / 2
    M = L - poly(r) * w - p
    jp = 2 * w * t + 2 * M * (poly(r) * w + p) + 3 * M**2
    jl = 2 * w * t + M * L
    for x, y, sg in [(6586945, -2424624, -1), (9047699, 1892413, 1)]:
        centre = {d: sp.Rational(x, 10**6), r: sp.Rational(y, 10**6)}
        J = sp.Matrix([[k.diff(j).eval(centre) for j in (d, r)] for k in (f, g)]).inv()
        f0 = J[0, 0] * f + J[0, 1] * g
        g0 = J[1, 0] * f + J[1, 1] * g
        dx, rx = (x - 2, x + 2), (y - 2, y + 2)
        assert [sign(f0, (i, i), rx) for i in dx] == [-1, 1]
        assert [sign(g0, dx, (i, i)) for i in rx] == [-1, 1]
        assert [sign(k, dx, rx) for k in (det, a, c, h, w, M, jp, jl)] == [
            -1,
            -1,
            -1,
            1,
            -1,
            sg,
            sg,
            sg,
        ]
    print("Two tau boxes and both gate determinants checked.")


if __name__ == "__main__":
    mat = initial(upstream())
    mixed(mat, True)
    mixed(mat, False)
    tau(mat)
