"""Two real charts across H=0. Run python -B h_zero.py with assertions."""

from math import comb

import sympy as sp
from radial_six import upstream

d, r = sp.symbols("delta r")
theta, P, W, A, B, U = sp.symbols("theta P W A B U")


def leading_matrix(old, p_axis=False):
    import a_shift_high as sh

    rows = list(sh.ee)
    rows[4] = sh.mix
    if p_axis:
        rows[6] += 2 * sh.p * sh.ee[4] + (sh.p - sh.a) * sh.ee[5]
    else:
        rows[6] = sh.twin + 2 * sh.q * sh.ee[4] + (sh.q + sh.b) * sh.ee[5]
    # In the new polynomial ring slots a,b,S11 stand for p,q,T.
    args = list(sh.ctx.gens())
    args[5] = (sh.S[13] - sh.b) / 4
    args[6] = (sh.S[14] - sh.a) / 4
    args[18] = sh.S[11] + 3 * (sh.S[14] * sh.S[13] - sh.a * sh.b) / 4
    assert sh.T.compose(*args) == sh.S[11]

    names = old.names
    convert = old.gg.symbols
    k, u, w, ell, g, q, p = names[:7]
    x, y, t0 = names[21], names[20], names[18]
    if p_axis:
        q, p, w, u = p, q, u, w
        rows[1], rows[2] = rows[2], rows[1]
        alpha, pivot = y, names[16]
        D = names[16] / 2 - 3 * names[19] * y / 8 + 3 * y * x**2 / 64
    else:
        alpha, pivot = -4, names[17]
        D = names[17] / 2 - 3 * names[19] * x / 8 - 3 * y**2 / 16 + 7 * x**3 / 64
    b0 = convert(sh.B.compose(*args)).subs({p: 0, t0: 0})
    assert (
        sp.expand(
            b0.subs(q, 0)
            - names[14]
            + names[17] * y / 2
            - 3 * names[19] * x * y / 8
            - y**3 / 8
            + y * x**3 / 32
            + x * names[16] / 2
        )
        == 0
    )
    assert sp.expand(b0.diff(q) - D + 3 * alpha * q**2 / 64) == 0
    ab = sp.solve(
        [b0 - alpha * U**3 * B, b0.diff(q) - alpha * U**2 * A],
        [names[14], pivot],
        dict=True,
    )[0]
    sub = {
        ell: 1,
        w: U,
        u: k * alpha * U**2 * W,
        q: r * U,
        p: k * alpha * U**2 * P,
        t0: k * alpha * U**3 * theta,
    }
    powers = [5, 8, 9, 8, 14, 14, 14]
    eqs = []
    for i, row in enumerate(rows):
        top = {}
        for m, v in row.compose(*args).to_dict().items():
            deg = 2 * m[0] + 2 * m[1] + 3 * m[2] + 3 * m[3] + 6 * m[4] - m[6] - m[18]
            if p_axis:
                deg += m[1] - m[2] + m[6] - m[5]
            assert deg <= powers[i]
            if deg == powers[i]:
                top[m] = v
        f = convert(sh.ctx.from_dict(top)).subs(ab).subs(sub)
        if i == 2:
            assert (
                sp.expand(f / U - 2 * (g - 1 - k**3 / 2) - r * (1 + 3 * k**3 / 4)) == 0
            )
            continue
        f = sp.cancel(f.subs(g, 1 - r / 2 + k**3 * (4 - 3 * r) / 8) / (k * alpha))
        f = sp.Poly(f, k)
        assert all(e % 3 == 0 for (e,) in f.monoms())
        f = sum(v * d ** (e // 3) for (e,), v in f.terms())
        f = sp.Poly(f, U)
        assert len(f.terms()) == 1 and f.degree() == [3, 2, 1, 3, 3, 3, 4][i]
        eqs.append(f.LC())
    m, rhs = sp.linear_eq_to_matrix(eqs, [theta, P, W, A, B])
    out = m.row_join(-rhs)
    assert out.free_symbols == {d, r}
    return out


def polynomials(mat):
    # F may be rescaled by a positive number, never by a negative one.
    def poly(f):
        return sp.Poly(f, d, r, domain=sp.QQ)

    f = poly(mat.det(method="domain-ge"))
    assert f.degree_list() == (8, 9)
    pieces = [
        poly((-1) ** j * mat.minor_submatrix(0, j).det(method="domain-ge"))
        for j in range(6)
    ]
    T, p, w, a, b, h = pieces
    x = poly(r)
    D0 = a + 3 * x**2 * h / 64
    b0 = b - x * D0 + x**3 * h / 64
    L = T - b / 2
    m = L - x * w - p
    guards = [
        w,
        3 * x * p - 4 * T,
        m,
        2 * w * T + m * L,
        2 * w * T + 2 * m * (x * w + p) + 3 * m**2,
    ]

    def tangent(z):
        return z.diff(d) * f.diff(r) - z.diff(r) * f.diff(d)

    jac = 2 * tangent(b0) * h * D0 + b0 * tangent(h) * D0 - 3 * b0 * h * tangent(D0)
    return f, h, D0, b0, [*guards, jac]


def sign(f, dx, rx):
    # Homogenize each variable separately. All endpoints use millionths.
    def basis(n, bounds):
        a, b = bounds
        return [
            [
                10 ** (6 * (n - i))
                * sum(
                    comb(i, j) * a ** (i - j) * b**j * comb(n - i, l - j)
                    for j in range(max(0, l + i - n), min(l, i) + 1)
                )
                for l in range(n + 1)
            ]
            for i in range(n + 1)
        ]

    m, n = f.degree_list()
    bd, br = basis(m, dx), basis(n, rx)
    rows = [[0] * (m + 1) for _ in range(n + 1)]
    for (i, j), c in f.clear_denoms(convert=True)[1].terms():
        rows[j] = [v + int(c) * b for v, b in zip(rows[j], bd[i])]
    sg = None
    for row in zip(*rows):
        for col in zip(*br):
            v = sum(x * y for x, y in zip(row, col))
            if not v:
                return 0
            if sg is None:
                sg = 1 if v > 0 else -1
            if v * sg < 0:
                return 0
    return sg


def check(mat):
    f, h, D0, b0, controls = polynomials(mat)
    boxes = [
        (1423, 1430, 826, 830, +1, -1, -1),
        (1430, 1440, 829, 834, +1, -1, -1),
        (1440, 1460, 833, 840, +1, -1, 0),
        (1450, 1460, 807, 809, -1, +1, -1),
        (1460, 1500, 808, 812, -1, 0, -1),
        (1500, 1540, 811, 814, -1, 0, -1),
        (1540, 1580, 813, 817, -1, -1, 0),
    ]
    for start, end, lo, hi, e, sd, sb in boxes:
        dx, rx = (start * 10000, end * 10000), (lo * 1000, hi * 1000)
        assert sign(f, dx, (rx[0],) * 2) == -e and sign(f, dx, (rx[1],) * 2) == e
        assert sign(f.diff(r), dx, rx) == e and sign(h, dx, rx) == -e
        assert not sd or sign(D0, dx, rx) == sd
        assert not sb or sign(b0, dx, rx) == sb
        assert [sign(z, dx, rx) for z in controls] == [1, 1, -1, 1, 1, 1]
    print("Two simple real arcs. Seven boxes, both guards and rank checked.")

    for i, lo in enumerate([826649, 839520, 807951, 816234]):
        e = 1 if i < 2 else -1
        dx = ([1423, 1460, 1450, 1580][i] * 10000,) * 2
        rx = (lo, lo + 1)
        assert sign(f, dx, (lo,) * 2) == -e and sign(f, dx, (lo + 1,) * 2) == e
        assert sign(b0, dx, rx) == (-1 if i % 2 == 0 else 1)
        if i % 2 == 0:
            assert sign(b0**2 * h - 2000 * D0**3, dx, rx) == -1
    print("All directions covered. The two starting ratios straddle 2000.")


if __name__ == "__main__":
    old = upstream()
    mq = leading_matrix(old)
    mp = leading_matrix(old, True)
    mp[3, :] -= r * (1 - r / 2 + d * (4 - 3 * r) / 8) * mq[1, :] + mq[4, :]
    mp[4, :] *= -1
    assert (mp - mq).applyfunc(sp.expand) == sp.zeros(6)
    check(mq)
