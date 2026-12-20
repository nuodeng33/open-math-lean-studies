"""One derivative present, simultaneous M and D estimates."""

from functools import lru_cache
from math import comb

import sympy as sp
from flint import fmpz_mat
from h_half import Q, coeff, det, from_sp, x, y
from h_zero import A, B, P, U, W, d, leading_matrix, r, theta
from radial_six import upstream

V = sp.Symbol("V")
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
        wt = [4, 5, 2, 6, 12, -4, -1]
        vec = [2, 3, 2, 3, 6, -1, 0]
    else:
        rows[4] -= k * w * y * rows[2]
        rows[5] += k * w * y * rows[2]
        rows[6] -= k * w * (5 * q * y / 4 - y**2 / 8 - x**3 / 32) * rows[2]
        wt = [4, 2, 5, 6, 12, -1, -4]
        vec = [2, 2, 3, 3, 6, 0, -1]
    wt += [0] * 28
    wt[18], wt[14], wt[16 if use_p else 17], wt[10] = -5, -3, -2, -1
    tops = []
    for i, f in enumerate(rows):
        n = [5, 8, 9, 8, 14, 14, 14, 0, 2, 2][i]
        degree = [7, 14, 17, 13, 25, 25, 24, -3, 1, 1][i]
        parts = {}
        for e, c in f.to_dict().items():
            b = list(map(int, e))
            z = n - sum(a * h for a, h in zip(b, vec)) + b[18] - b[12 if use_p else 13]
            m = degree - sum(a * h for a, h in zip(b, wt))
            assert min(z, m) >= 0, (i, z, m)
            if use_p:
                # At the second scale N=s/a, a=sqrt(|y|), t/s^2 bounded.
                e0 = z + b[12]
                ay = b[2] + b[5] + b[18] + b[16] + b[14] + b[20] - int(i != 2)
                lu = (
                    b[1]
                    + 2 * b[2]
                    + b[6]
                    + 2 * b[5]
                    + 3 * b[18]
                    + 2 * b[16]
                    + 3 * b[14]
                    - [3, 2, 1, 3, 3, 3, 4, 3, 3, 3][i]
                )
                es = 2 * e0 + lu + b[10]
                ea = 2 * ay - lu
                assert es == m and es + 2 * ea >= 0
            if m == 0 and not b[10]:
                assert z == 0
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
        old.names[14]: a * U**3 * (B - r * A - r**3 / 32),
        old.names[16 if use_p else 17]: a * U**2 * (A + 3 * r**2 / 64),
        old.names[12 if use_p else 13]: a * U**2 * V / k,
    }
    assert sp.cancel(tops[2].subs(values) - 2 * U * (g - G.subs(d, k**3))) == 0
    L = theta - B / 2
    for f, goal in zip(
        tops[7:], [a * U**3 * B, k * a * U**3 * L, k * a * U**3 * (L - r * W - P)]
    ):
        assert sp.cancel(f.subs(values) - goal) == 0
    values[g] = G
    eqs = []
    for i, j in enumerate([3, 2, 1, 3, 3, 3, 4]):
        if i != 2:
            b = sp.Poly(sp.cancel(tops[i].subs(values) / (k * a * U**j)), k)
            assert all(e % 3 == 0 for (e,) in b.monoms())
            eqs.append(sum(v * d ** (e // 3) for (e,), v in b.terms()))
    m, b = sp.linear_eq_to_matrix(eqs, [theta, P, W, A, B, V])
    return m.row_join(-b).applyfunc(sp.expand)


def initial(old):
    m = axis(old, False)
    mp = axis(old, True)
    mp[3, :] -= r * G * m[1, :] + m[4, :]
    mp[4, :] *= -1
    assert (m - mp).applyfunc(sp.expand) == sp.zeros(6, 7)
    base = leading_matrix(old)

    col = sp.Matrix(
        [
            -r,
            4,
            6 * r - 4,
            -3 * d * r**2 / 8 + 17 * d * r / 4 - 3 * d - r**2 / 2 + 6 * r - 18,
            -3 * d * r + 2 * d - 4 * r + 16,
            9 * d * r**2 / 2 - 5 * d * r / 2 + 6 * r**2 - 26 * r + 8,
        ]
    )
    assert (m - base[:, :5].row_join(col).row_join(base[:, 5:])).applyfunc(
        sp.expand
    ) == sp.zeros(6, 7)
    print("Both derivative matrices, weights and original gate rows checked.")
    return m


@lru_cache(maxsize=128)
def basis(n, a, b):
    # Coefficients of (a+bx)^i (1+x)^(n-i).
    return fmpz_mat(
        [
            [
                sum(
                    comb(i, j) * a ** (i - j) * b**j * comb(n - i, t - j)
                    for j in range(max(0, t + i - n), min(t, i) + 1)
                )
                for i in range(n + 1)
            ]
            for t in range(n + 1)
        ]
    )


def positive(f, box):
    a, b, c, h = box
    vals = basis(f.nrows() - 1, a, b) * f * basis(f.ncols() - 1, c, h).transpose()
    return all(v > 0 for v in vals.entries())


def cofactors(m):
    v = [
        from_sp(
            (-1) ** i
            * m.extract(range(6), [j for j in range(7) if i != j]).det(
                method="domain-ge"
            )
        )
        for i in range(7)
    ]
    assert all(not sum(from_sp(a) * b for a, b in zip(row, v)) for row in m.tolist())
    return v


def verify(polys, box, code, cut, seed):
    if code == "Q":
        d0 = Q(1452, 100) + x / 1000
        z = (
            Q(59479, 100000)
            + y / 10**7
            - Q(53064, 10**6) * x / 1000
            + Q(42, 10**4) * x**2 / 10**6
        )
    else:
        d0 = x / 10**6
        z = y / 10**6 - d0 / 25 if code == "L" else y / 10**6
    t, p, w, a, b, v, g = [f.compose(d0, z) for f in polys]
    D = a + 3 * z**2 * g / 64
    B = b - z * a - z**3 * g / 32
    H = z * p - 4 * t / 3
    L = t - b / 2
    m = L - z * w - p
    jp = 2 * w * t + 2 * m * (z * w + p) + 3 * m**2
    jl = 2 * w * t + m * L

    def row(f, n, k):
        return [f.derivative(i) * g - k * f * g.derivative(i) for i in range(2)] + [
            n * f
        ]

    jac = det([row(D, 2, 1), row(B, 3, 1), row(H * v, 5, 2)])
    jac, rem = divmod(jac, g)
    assert not rem
    u = [D, B, H, v, g, w, m, jp, jl, jac]
    u = [h if s == "+" else -h for h, s in zip(u, cut[0])]
    cond = u[:4]
    if cut[1]:
        cond.append(cut[1] * (100 * u[0] ** 3 - u[1] ** 2 * u[4]))
    a = list(map(coeff, cond))
    b = list(map(coeff, u[4:]))
    s, t = seed
    assert box[0] < s < box[1] and box[2] < t < box[3]
    assert all(positive(p, (s, s, t, t)) for p in a + b)

    def split(bx):
        if any(positive(-f, bx) for f in a):
            return 1
        if all(k != l for k, l in zip(bx, box)) and all(positive(f, bx) for f in b):
            return 1
        x0, x1, y0, y1 = bx
        assert max(x1 - x0, y1 - y0) > 1, bx

        def halves(l, h):
            m = (l + h) // 2
            return [(l, m), (m, h)] if h - l > 1 else [(l, h)]

        return sum(
            split((a0, a1, b0, b1))
            for a0, a1 in halves(x0, x1)
            for b0, b1 in halves(y0, y1)
        )

    n = split(box)
    print(code, cut, n, flush=True)


cases = [
    ((-40, 1330, -950, 700), "Q", ("+--+++-++-", 0), (1080, 100)),
    (
        (15450000, 16750000, 1165000, 1166400),
        "L",
        ("-+-+++-++-", 1),
        (16357547, 1165255),
    ),
    (
        (57000000, 61000000, 1449000, 1459000),
        "I",
        ("+++---+---", 0),
        (58685535, 1454283),
    ),
    ((60000000, 145000000, 833000, 845000), "I", ("---+--+++-", 0), (94748428, 841226)),
    ((45000000, 90000000, 828000, 844000), "I", ("+--+--+++-", -1), (65377358, 836755)),
]


if __name__ == "__main__":
    polys = cofactors(initial(upstream()))
    for case in cases:
        verify(polys, *case)
