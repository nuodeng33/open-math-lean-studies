"""Uniform fourth-root bounds. Verify every monomial and the limit matrix."""

import h_half as hf
import h_transverse as ht
import sympy as sp
from h_confinement import raw
from h_finite import W as wb
from h_finite import eps, g1, g2, sub, v, x, y
from h_finite import q as qb
from h_zero import d, r

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


def initial(old):
    import a_shift_high as sh

    x0, y0, s = sh.S[14], sh.S[13], sh.S[12]
    args = list(sh.ctx.gens())
    args[5], args[6] = (y0 - sh.b) / 4, (x0 - sh.a) / 4
    args[18] += 3 * (x0 * y0 - sh.a * sh.b) / 4
    args[16] = 2 * sh.S[9] + 3 * s * y0 / 4 - 3 * y0 * x0**2 / 32
    args[17] = 2 * sh.S[10] + 3 * s * x0 / 4 + 3 * y0**2 / 8 - 7 * x0**3 / 32
    args[14] += (
        args[17] * y0 / 2
        - 3 * s * x0 * y0 / 8
        - y0**3 / 8
        + y0 * x0**3 / 32
        + x0 * args[16] / 2
    )
    M0 = sh.M.compose(*args)
    args[10] = 2 * sh.S[3] - M0.subs({i: 0 for i in (5, 6, 14, 17, 18)})
    cut = {j: 0 for j in (5, 6, 14, 17, 18)}
    C = M0.derivative(5).subs(cut)
    hh = [sh.one]
    for i in range(1, 11):
        val = args[23 - i].subs(cut) if i > 1 else sh.zero
        hh.append((val - sum((hh[j] * hh[i - j] for j in range(1, i)), sh.zero)) / 2)
    assert C == hh[10] / 2
    vals = list(sh.ctx.gens())
    vals[13] = 5 * sh.S[6] - 4 * C
    assert C.compose(*vals) == sh.S[6]
    args = [t.compose(*vals) for t in args]

    rows = list(sh.ee)
    rows[4] = sh.mix
    rows[6] = sh.twin + 2 * sh.q * sh.ee[4] + (sh.q + sh.b) * sh.ee[5]
    rows.extend([sh.B, sh.L, sh.L - sh.q * sh.u - sh.p * sh.w])
    rows = [f.compose(*args) for f in rows]
    k, _, w, _, _, beta, _ = sh.ctx.gens()[:7]
    rows[4] -= k * w * y0 * rows[2]
    rows[5] += k * w * y0 * rows[2]
    rows[6] -= k * w * (5 * beta * y0 / 4 - y0**2 / 8 - x0**3 / 32) * rows[2]
    parts = []
    for f, n, j in zip(
        rows, [5, 8, 9, 8, 14, 14, 14, 0, 2, 2], [3, 2, 1, 3, 3, 3, 4, 3, 3, 3]
    ):
        coeff = {}
        for m, h in f.terms():
            pwr = (
                n
                - sum(i * b for i, b in zip([2, 2, 3, 3, 6, 0, -1], m))
                + m[18]
                - m[10]
                - m[13]
                - 2 * m[34]
            )
            unit = (
                2 * m[1]
                + m[2]
                + m[5]
                + 2 * m[6]
                + 3 * (m[18] + m[10] + m[14] + m[34])
                + 2 * (m[13] + m[17])
                - j
            )
            assert pwr >= 0 and pwr + unit >= 0
            if not pwr and not unit:
                coeff[m] = h
        parts.append(old.gg.symbols(sh.ctx.from_dict(coeff)))
    k, u, w, ell, g, beta, p = old.names[:7]
    alpha = sp.Integer(-4)
    t, P, W, U, A, C, V = sp.symbols("theta P W U A C V")
    v1, z = sp.symbols("v1 z")
    g0 = 1 - r / 2 + d * (4 - 3 * r) / 8
    vals = {
        ell: 1,
        old.names[13]: alpha * U**2 * v1 / k,
        old.names[34]: k * alpha * U**3 * z,
        old.names[18]: k * alpha * U**3 * t,
        old.names[10]: alpha * U**3 * V / k,
        old.names[14]: alpha * U**3 * (C - r * A - r**3 / 32),
        old.names[17]: alpha * U**2 * (A + 3 * r**2 / 64),
        u: k * alpha * U**2 * W,
        w: U,
        beta: r * U,
        p: k * alpha * U**2 * P,
    }
    assert sp.cancel(parts[2].subs(vals) - 2 * U * (g - g0.subs(d, k**3))) == 0
    L0 = t - C / 2 - z / 2
    for row, goal in zip(
        parts[7:],
        [alpha * U**3 * C, k * alpha * U**3 * L0, k * alpha * U**3 * (L0 - r * W - P)],
    ):
        assert sp.cancel(row.subs(vals) - goal) == 0
    vals[g] = g0
    eqs = []
    for i, n in enumerate([3, 2, 1, 3, 3, 3, 4]):
        if i == 2:
            continue
        f = sp.Poly(sp.cancel(parts[i].subs(vals) / (k * alpha * U**n)), k)
        assert all(e % 3 == 0 for (e,) in f.monoms())
        eqs.append(sum(v * d ** (e // 3) for (e,), v in f.terms()))
    mat, rhs = sp.linear_eq_to_matrix(eqs, [t, P, W, A, C, V, v1, z])
    mat = mat.row_join(-rhs)

    ref = ht.axis(old, False)
    basic = hf.initial(old)
    expected = basic[:, :6].row_join(ref[:, 4:6]).row_join(basic[:, 6])
    assert (mat - expected).applyfunc(sp.expand) == sp.zeros(6, 9)
    print("Both powers nonnegative. Nine columns checked from the original q axis.")
    return mat


def finite():
    forms = raw()
    forms = [sub(f, {2: wb + eps * (qb * g2 - v[16])}) for f in forms]
    forms[3] -= eps * g1 * forms[0]
    forms[4] -= eps * qb * (5 * v[19] / 8 - 13 * x**2 / 32) * forms[1]
    forms[5] += eps * qb * g1 * forms[1]
    forms[6] -= (
        eps
        * qb
        * (v[16] + (5 * v[19] / 8 - 15 * x**2 / 32) * qb + y * x**2 / 64)
        * forms[1]
    )
    lam = {
        0: 1,
        1: 1,
        2: 1,
        4: 1,
        14: 1,
        35: 1,
        37: 1,
        40: 1,
        **{j: 2 for j in range(22, 35)},
    }
    # m=a*q^2, J=m^2*j.
    da = {
        0: 2,
        1: 2,
        2: 3,
        4: 3,
        10: 1,
        13: 1,
        14: 3,
        17: 1,
        35: 3,
        37: 2,
        40: 2,
        **{j: 3 for j in range(22, 35)},
    }
    dq = {
        0: 1,
        1: 3,
        2: 1,
        10: 2,
        13: 1,
        14: 3,
        17: 2,
        37: 3,
        38: 1,
        40: 4,
        **{j: 3 for j in range(22, 35)},
    }
    # q=R*sqrt(m),J=lambda q^6/m.
    dR = {
        0: 3,
        1: 5,
        2: 1,
        13: -1,
        14: 3,
        17: 2,
        37: 5,
        38: 1,
        40: 6,
        **{j: 9 for j in range(22, 35)},
    }
    order = [1, 1, 1, 2, 2, 2, 2, 1]
    pa = [2, 2, 3, 5, 5, 5, 5, 2]
    pq = [4, 3, 1, 4, 4, 4, 5, 4]
    pR = [6, 5, 1, 6, 6, 6, 7, 6]

    def wt(t, w):
        return sum(int(t[i]) * j for i, j in w.items())

    for i, f in enumerate(forms):
        for b, _ in f.terms():
            n = wt(b, lam) - order[i] - b[34]
            g = wt(b, da) - pa[i] - b[34]
            j = wt(b, dq) - pq[i] + b[34]
            r0 = wt(b, dR) - pR[i] - 3 * b[34]
            assert min(n, g, j, r0) >= 0
            assert 2 * g == 6 * n + j - r0 + 2 * b[17]
            if n == 0 and not b[17] and not b[34]:
                assert not (g or j or r0)
    print("Finite and small axis powers with one independent normalized R15.")


if __name__ == "__main__":
    # h_finite loads the pinned modules once.
    import a_index_zero as old

    initial(old)
    finite()
