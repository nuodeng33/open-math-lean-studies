"""The p axis of the quartic H scale. Check against the q-axis degree matrix."""

import quarter_positive as qp
import sympy as sp
from h_zero import d, r
from radial_six import upstream

if not __debug__:
    raise RuntimeError("Enable assertions.")


def linear(x, y, s12, s8, s4, s1):
    # Return y*Q_p to allow a polynomial check also at y=0.
    return (
        -s1
        + y * s4 / 4
        - y
        * (
            192 * s12 * y**2 * x
            - 48 * s12 * x**4
            + 16 * y**4
            - 120 * y**2 * x**3
            + 17 * x**6
            + 256 * x**2 * s8
        )
        / 16384
    )


def residue_identity():
    X, a, b, c, l, n, gamma, beta, eta = sp.symbols("X a b c l n gamma beta eta")
    e = X**4 + a * X**2 + b * X + c
    S = sp.Poly(e**4 + l * e**2 + n * e + gamma * X**2 + beta * X + eta, X)
    assert sp.expand(linear(*(S.nth(i) for i in (14, 13, 12, 8, 4, 1))) + beta) == 0


def initial(old, matrix):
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
    cut2 = {14: 0, 17: 0}
    assert m0 - m0.subs(cut2) == x**2 * (2 * sh.S[7] - y * sh.S[10]) / 32
    assert mq - mq.subs(cut2) == 3 * x**2 * sh.S[10] / 32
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
    rows[6] += 2 * sh.p * sh.ee[4] + (sh.p - sh.a) * sh.ee[5]
    rows[1], rows[2] = rows[2], rows[1]
    rows = [f.compose(*args).compose(*sub) for f in rows]
    k, u, _, _, _, _, p = sh.ctx.gens()[:7]
    rows[5] += k * u * y * x * rows[2] / 4
    rows[6] -= k * u * y * (x**2 / 32 - 5 * p * x / 16) * rows[2]
    parts = []
    js = [3, 2, 1, 3, 3, 3, 4]
    for idx, (f, n, j) in enumerate(zip(rows, [5, 8, 9, 8, 14, 14, 14], js)):
        coeff = {}
        for b, c in f.terms():
            power = (
                n
                - sum(i * v for i, v in zip([2, 3, 2, 3, 6, -1, 0], b))
                + b[18]
                - b[10]
                - b[12]
                - 2 * b[34]
            )
            unit = (
                b[1]
                + 2 * b[2]
                + 2 * b[5]
                + b[6]
                + 3 * (b[18] + b[10] + b[14] + b[34])
                + 2 * (b[12] + b[16])
                - j
            )
            assert power >= 0 and power + unit >= 0
            # Joint limit y -> 0.  Write a=|y|^(1/9), U=n*u/a,
            # t=a^2*n*lambda*t0.  Count y, S1/a^3 and R13/a separately.
            alpha = sum(b[k] for k in (2, 5, 10, 12, 14, 16, 18, 20, 34)) - int(
                idx != 2
            )
            exp_a = 2 * power - unit + 9 * alpha + 3 * b[8] + b[32]
            assert exp_a >= 0
            if power == 0:
                assert unit == 0 and exp_a == 0
            if exp_a == 0 and power + unit == 0 and power:
                assert (power == 2 and b[8] == 1) or (power == 3 and b[30] == 1)
            if power + unit == 0 and not (b[17] or b[13]):
                coeff[b] = c
        parts.append(old.gg.symbols(sh.ctx.from_dict(coeff)))

    k, u, w, ell, g, q, p = old.names[:7]
    theta, P, W, U, D, E, V, v = sp.symbols("theta P W U D E V v")
    x, y = old.names[21], old.names[20]
    vals = {
        ell: 1,
        u: U,
        w: k * y * U**2 * W,
        p: r * U,
        q: k * y * U**2 * P,
        old.names[18]: k * y * U**3 * theta,
        old.names[14]: y * U**3 * E,
        old.names[16]: y * U**2 * D,
        old.names[10]: y * U**3 * V / k,
        old.names[12]: y * U**2 * v / k,
        old.names[34]: 0,
    }
    G = 1 - r / 2 + k**3 * (4 - 3 * r) / 8
    assert sp.expand(parts[2].subs(vals) - 2 * U * (g - G)) == 0
    vals[g] = G
    eqs = []
    for i, j in enumerate(js):
        if i != 2:
            eqs.append(sp.expand(parts[i].subs(vals) / (k * y * U**j)))
    eqs[3] += eqs[4] - r * G * eqs[1]
    eqs[4] *= -1
    eqs[5] += k * (4 * y**2 + x**3) * eqs[1] / (32 * U)
    Q = linear(x, y, old.names[19], old.names[15], old.names[11], old.names[8]) / y
    R = old.names[30] - 3 * (x * old.names[32] + y * old.names[33]) / 4
    coords = sp.Matrix([theta, P, W, D, E, V, v, k**2 * Q / U**2, 1])
    eqs[0] -= R / (y * U**3)
    assert all(not sp.expand(f) for f in sp.Matrix(eqs) - matrix.subs(d, k**3) * coords)
    print(
        "p-axis projections, uniform y weights, extra columns and common matrix checked."
    )


if __name__ == "__main__":
    residue_identity()
    old = upstream()
    matrix = qp.initial(old)
    initial(old, matrix)
    qp.proof(matrix)
