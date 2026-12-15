"""Extra signs for the absolute d-cut index, using pinned upstream ebd7f530.
Run with python -B audit.py /path/to/degree32/synthesis [--slices].
All checks are exact or based on outward bounds.
"""

import sys
from collections import Counter
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
up = Path(sys.argv[1]).resolve(strict=True)
sys.path[:0] = [
    str(up),
    str(up.parent / "a_exchange" / "boundary_chart"),
    str(Path(__file__).resolve().parents[1] / "MORSE-A-15"),
]

import sympy as sp
from a_high_norm import pole_row
from a_real_finite_flag import cv, sy


def d0():
    rows = [pole_row(i) for i in [1, 2, 3, 4, 5]]
    h1, h2, h3, _h4, _h5 = [r.subs({0: 0, 36: 0}) for r in rows]
    z = rows[3] + rows[4] / 2
    B = -h3.derivative(39)
    s, u, w, l = sy[:4]
    b, a, T, p, q, x = sy[5], sy[6], sy[36], sy[37], sy[38], sy[39]
    g = T * l - (cv(B) + 3 * a * a * T) / 2 - q * u - p * w - s * sy[34] / 2
    Y1 = cv(z.derivative(0).subs({0: 0, 36: 0}))
    G0 = cv(z.subs({0: 0}))
    factors = []
    I = sp.Symbol("I")
    for xx, c, j in [(0, -8, 1), (sp.Rational(1, 4), 16, 2)]:
        head = {x: xx, u: j * I / q, w: -j * I / p, T: 0}
        coeffs = [
            sp.diff(g - c * G0, t) for t in (T, p, q, x, u, w, l, a, b, *sy[7:22])
        ]
        at_zero = {sy[14]: sp.solve(cv(B), sy[14])[0]}
        assert all(sp.cancel(v.subs(head).subs(at_zero)) == 0 for v in coeffs)
        delta = sp.cancel(sp.diff(g, s) - c * Y1.subs(head))
        assert not delta.has(sy[34])
        assert not delta.free_symbols.intersection({*sy[7:12], *sy[22:35]})
        factors.append(delta)
        if j == 1:
            assert sp.cancel(delta.diff(sy[12]) - 2 * I / q) == 0
        if j == 2:
            sub = {}
            for row, var in [(cv(h1), sy[17]), (cv(h2), sy[16]), (cv(B), sy[14])]:
                sub[var] = sp.solve(row.subs(head).subs(sub), var)[0]
            reduced = sp.factor(delta.subs(sub, simultaneous=True))
            expected = (
                -16
                * I**2
                * (
                    2 * sy[19] * p * q
                    - 12 * a * a * p * q
                    - 7 * a * p * p * q
                    + b * p**3
                    - 8 * l * p * q
                    - q**3
                )
                / (p * q) ** 2
            )
            assert sp.cancel(reduced - expected) == 0
    print("S5 and lambda pivots verified.")
    return factors, cv(B), cv(h1), I


def sample():
    factors, B, h1, I = d0()
    l = sy[3]
    b, a, T, p, q, x = sy[5], sy[6], sy[36], sy[37], sy[38], sy[39]
    S = [-1, 1, 1, -1, -3, -1, -1, 8, 3, 1, -3, -3, -1, -3, -1]
    H = S[14] * S[13] - sp.Rational(4, 3) * S[11]
    sub = {
        **dict(zip(sy[7:22], S)),
        T: 0,
        q: H / p,
        b: (S[13] - H / p) / 4,
        a: (S[14] - p) / 4,
    }
    D = sp.cancel(-B.subs(sub) / 2)
    sextic = sp.Poly(sp.cancel(D * p**3), p)
    crit = sp.Poly(p * sextic.diff().as_expr() - 3 * sextic.as_expr(), p)
    assert crit.count_roots(-sp.oo, 0) == crit.count_roots(0, sp.oo) == 1
    x0, y0, z0 = S[14], S[13], S[11]
    assert (
        -48 * z0**2
        + 192 * z0 * y0 * x0
        + 128 * S[12] * y0**2
        - 128 * y0**2 * x0**2
        - 192 * S[9] * y0
        < 0
    )
    assert 2 * x0**2 - 5 * S[12] > 0 and y0 * H < 0
    print(sextic)
    Iv = -p * D.diff(p) / 2
    lv = sp.solve(h1.subs({x: 0, sy[1]: I / q, sy[2]: -I / p}), l)[0]
    sub.update({I: Iv, l: lv.subs(sub).subs({I: Iv})})
    vals = []
    for delta in factors:
        f = sp.cancel(delta.subs(sub, simultaneous=True))
        n, d = f.as_numer_denom()
        vals.append(sp.rem(n * d, sextic.as_expr(), p))

    def evaluate(f, I):
        a, b = I
        lo = hi = 0
        for c in sp.Poly(f, p).all_coeffs():
            z = [lo * a, lo * b, hi * a, hi * b]
            lo, hi = min(z) + c, max(z) + c
        assert lo * hi > 0
        return int(sp.sign(lo))

    tab = []
    for isolator, mul in sextic.intervals(eps=sp.Rational(1, 10**25)):
        assert mul == 1
        tab.append(tuple(evaluate(f, isolator) for f in vals))
    assert tab == [(-1, -1), (-1, -1), (1, 1), (1, 1)]
    v = sp.Symbol("v")
    A = -2 * sp.series(
        sp.sqrt(1 + sum(S[i] * v ** (16 - i) for i in range(7, 15))), v, 0, 10
    ).coeff(v, 9)
    assert A == sp.Rational(83, 16)
    # a-shift-zero A0(3H) coincides identically with the radical coefficient.
    x, y, z, r, w, f, g = sp.symbols("x y z r w f g")
    P = 3 * x * y - 4 * z
    A0 = (
        16 * w * y
        - 12 * r * y * x
        - 4 * r * P
        - 4 * y**3
        + y * x**3
        + 3 * x**2 * P
        + 16 * x * f
        - 32 * g
    ) / 32
    root = [sp.S.One]
    for i, c in enumerate([0, x, y, r, z, w, f, 0, g], 1):
        root.append(
            (sp.sympify(c) - sum(root[j] * root[i - j] for j in range(1, i))) / 2
        )
    assert not sp.expand(A0 + 2 * root[9])
    print(tab, A)


sample()


def balanced():
    from a_balanced_zero_index import M0, G, P, Q, T, h, polynomials, x, y

    pol, ep = polynomials()
    pt = {P: 0, Q: 0, h: 0, G: sp.Rational(1, 2), T: 8 * x * y}
    pivot = sp.Matrix(pol[:6]).jacobian([G, h, P, Q, y]).subs(pt)
    idx = [1, 3, 4, 5, 0]
    assert pivot.extract(idx, list(range(5))).det() != 0
    # S7 in the t derivative of the normalized d at h=0
    rhs = sp.Matrix([ep[i].subs(pt).diff(sy[14]) for i in idx])
    grad = sp.Matrix([0, 8 * x * y, -y, -x, 0])
    value = (-grad.T * pivot.extract(idx, list(range(5))).inv() * rhs)[0] - sp.Rational(
        1, 2
    )
    assert sp.cancel(value) == -sp.Rational(1, 9)
    assert not (y * ep[1] - x * ep[2]).subs(pt).has(sy[14])
    # If h != 0 and d vanishes to leading order, substitute v = h + (4h)^(-1)
    v = h + 1 / (4 * h)
    F = pol[3].subs(
        {
            x: P * v,
            y: Q * v,
            T: 2 * P * Q * v**2 / (h**2 + sp.Rational(1, 4)),
            G: h**2 + sp.Rational(1, 2) - h * (h**2 + sp.Rational(3, 4)) / (2 * v),
        },
        simultaneous=True,
    )
    assert sp.gcd(sp.cancel(F / (P * Q)).as_numer_denom()[0], M0, h) == 1
    print("Both balanced cases checked.")


balanced()

import a_joint_211 as joint
import a_quadratic_113 as quad
from joint_six_replay import divs, interval, mulv, scale, sg, sumv

O = (1 << 192, 1 << 192)


def joint_count():
    data, _, roots = joint.data()
    f, C, D = joint.read(data)
    rows = joint.integer_rows()
    answers = joint.evaluate(f, C, D, roots, rows, 1024)
    total = []
    for p, (sign_y, ss, sv, sk, sf, j) in zip(roots, answers, strict=True):
        if sk < 0:
            continue
        den = interval(D, p, 1024)
        _G, _k, U, V, Y, L = [divs(interval(t, p, 1024), den) for t in C]
        c = sg(sumv(scale(2, sumv(U, V, L)), scale(-1, Y), O))
        total.append(-sign_y * j * c)
    assert Counter(total) == {1: 16, -1: 10}
    print(211, len(total), sum(total) * 2, Counter(total))


def quad_count():
    data, _, roots = quad.data()
    f, C, D = quad.read(data)
    rows = quad.expressions()[-1]
    answers = quad.evaluate(f, C, D, roots, rows, 512)

    def coefficients(row, G, U, L, k):
        def value(m):
            res = O
            for power, v in zip(m, (k, U, O, L, G, O)):
                for i in range(power):
                    res = mulv(res, v)
            return res

        return tuple(
            sumv(*(scale(c, value(m)) for m, c in row.items() if (m[2], m[5]) == e))
            for e in ((1, 0), (0, 1), (0, 0))
        )

    def minor(a, b, c, d):
        return sumv(mulv(a, d), scale(-1, mulv(b, c)))

    total = []
    for p, (sk, su, sw, sb, sv, j) in zip(roots, answers, strict=True):
        if sk < 0:
            continue
        den = interval(D, p, 512)
        G, U, L, k = [divs(interval(t, p, 512), den) for t in C]
        a, b, c = coefficients(rows[0], G, U, L, k)
        d, e, f0 = coefficients(rows[2], G, U, L, k)
        det = minor(a, b, d, e)
        W = divs(minor(b, c, e, f0), det)
        B = divs(minor(c, a, f0, d), det)
        assert sg(B) == sb and sg(W) == sw
        cut = sumv(
            mulv(sumv(scale(-3, L), scale(-1, U)), sumv(O, scale(-4, B))),
            scale(4, W),
            scale(2, O),
            scale(-10, B),
        )
        total.append(-sg(cut) * j)
    assert Counter(total) == {1: 6, -1: 9}
    print(113, len(total), sum(total) * 2, Counter(total))


joint_count()
quad_count()

from a_polar_25 import N, cn, d, qn, r, xn

u25 = sp.rem(((1 - 3 * qn) * d - qn) * r + 2 * cn + 4 * xn, N, d)
assert sp.gcd(u25, N, d) == 1
print("d-head(25)", sp.gcd(u25, N, d))

if "--slices" in sys.argv:
    import slices as ms

    ms.ctx.prec = 1024
    expected = {
        1: [4, 4],
        2: [4, 3],
        4: [0, 2],
        8: [-1, 1],
        16: [-1, -1],
        32: [-1, -1],
        64: [-1, -2],
    }
    for k, reference in expected.items():
        W, _, L, h, Y, *_ = ms.build(ms.Q(k), ms.s0, ms.r0)
        xi = [0, 0]
        for X in ms.point(W, *ms.lift(W, None)):
            dj = ms.sg(ms.jac(W, X))
            ell = ms.evaluate(L, X)
            X[0] = -ms.evaluate(Y, X) / (2 * ell)
            if ms.sg(ms.evaluate(h, X)) < 0:
                e = ms.sg(ell)
                xi[0 if e > 0 else 1] += e * dj
        assert xi == reference
        print(k, xi, xi[0] - xi[1])
