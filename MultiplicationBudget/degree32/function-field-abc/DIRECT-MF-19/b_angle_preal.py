"""The unbounded physical p-axis with q finite and nonzero.
The dual variable m is Y29/q. All elimination is over Q.
"""

from itertools import combinations

import b_angle_even as ev
import b_hzero as z
import sympy as sp
from b_angle_out import Pe, Q, R, U, d, e, s, t, u, v, w
from b_growth import ctx, gs, names, one, sub, zero
from flint import fmpz_mpoly_ctx

m, j, l, alpha = sp.symbols("m j l a")


def initial():
    J = Q[15] + 3 * v * Q[12]
    K = 8 * sum(i * Pe[i] * Q[15 - i] for i in range(2, 7)) / 15 + 3 * Q[15] + v * Q[12]
    phi = -J + m * K + d * R + e * U
    E = [U, R, *[phi.diff(i) for i in (u, v, w, s, t)]]
    for sec, lets, rad in [
        ({s: 1, v: 0}, (m, d, e, t, u, w), (m - 3, d, e, t, u, w)),
        ({u: 0, v: 1, d: 0}, (m, e, t, w, s), (m + 5, e, w, s)),
    ]:
        A = sp.groebner([f.subs(sec) for f in E], *lets, domain="QQ", order="grevlex")
        assert all(A.contains(f**4) for f in rad)

    def half(f):
        return sp.expand(sp.cancel(f.subs(s, l * v) / v)).subs(v**2, j)

    g1, g2, h1, k1 = map(half, [U, R, J, K])
    M, g = sp.linear_eq_to_matrix([g1, g2], j, t)
    det = sp.factor(M.det().subs(u, 1))
    N, P = [sp.factor(v0.subs(u, 1)) for v0 in M.adjugate() * g]
    L = -h1 + m * k1 + 2 * (m + 1) * u * g2 + e * g1
    eq = [
        sp.expand(f.subs(u, 1))
        for f in [-h1 + m * k1, *[L.diff(i) for i in (u, w, l, j, t)]]
    ]
    A8 = (
        54 * l**8
        - 891 * l**7
        + 5013 * l**6
        - 14658 * l**5
        + 24280 * l**4
        - 22757 * l**3
        + 11583 * l**2
        - 3024 * l
        + 324
    )
    P8 = (
        7 * l**8
        - 148 * l**7
        + 1300 * l**6
        - 6276 * l**5
        + 17542 * l**4
        - 28804 * l**3
        + 27284 * l**2
        - 13524 * l
        + 2583
    )
    assert sp.expand(sp.resultant(det, N, w) + 32 * (l - 3) * A8) == 0
    assert det.subs({l: 3, w: -1}) == 0 and P.subs({l: 3, w: -1}) != 0
    assert det.subs(l, 0) != 0 and not det.subs(l, 0).has(w)
    T = sp.solve(g1.subs(u, 1), t)[0]
    W0 = sp.solve(det, w)[0]
    eqs = []
    for f in eq:
        num, den = sp.cancel(f.subs(t, T).subs(w, W0)).as_numer_denom()
        assert sp.degree(sp.gcd(A8, den), l) == 0
        eqs.append(sp.rem(num, A8, l))
    assert sp.groebner([A8, *eqs], e, m, j, l, order="grevlex", domain="QQ").contains(
        sp.Integer(1)
    )

    ring = fmpz_mpoly_ctx.get(("w", "l"))

    def fp(g):
        return ring.from_dict(
            {x: int(c) for x, c in sp.Poly(sp.expand(g), w, l, domain="ZZ").terms()}
        )

    def sym(G):
        return sum(int(k) * w ** int(i) * l ** int(j0) for (i, j0), k in G.terms())

    D, n0, p0 = map(fp, [det, N, P])

    def conv(f):
        return sum(
            fp(15 * z0) * n0**x * p0**y * D ** (2 - x - y)
            for (x, y), z0 in sp.Poly(f, j, t).terms()
        )

    A = [[conv(f.diff(m)), conv(f.diff(e)), conv(f.subs({m: 0, e: 0}))] for f in eq]
    out = []
    for ids in combinations(range(len(A)), 3):
        a, b, c = (A[i] for i in ids)
        M0 = sum(
            a[i] * (b[(i + 1) % 3] * c[(i + 2) % 3] - b[(i + 2) % 3] * c[(i + 1) % 3])
            for i in range(3)
        )
        assert not M0.is_zero()
        while (M0 % D).is_zero():
            M0 = M0 // D
        out.append(M0.primitive()[1])
    ans = out[0].resultant(out[1], 0)
    for f in out[2:]:
        ans = ans.gcd(out[0].resultant(f, 0))
    assert sp.Poly(sym(ans), l).monic() == sp.Poly((l - 1) ** 2 * P8 * A8**3, l).monic()
    for h0 in [l - 1, P8, A8]:
        assert sp.groebner([h0, *map(sym, out[:3])], w, l, domain="QQ").contains(N**3)
    print("first physical scaling PASS", flush=True)


def t_dominant():
    H = [(2, 1, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1), (2, 1, 0), (2, 0, 1), (1, 1, 1)]
    dirs = [(2, i, max(2, 2 * i - 4)) for i in (2, 3, 4)]
    W = {}
    for i in range(1, 7):
        rows = sp.Poly(ev.F[i].diff(t).subs(ev.o, 0), u, v, w, s, d, e)
        f = 0
        for ex, c0 in rows.terms():
            x, y, z0, ll, k, h = ex
            exp = (x + 2 * z0 + ll + h, y + ll, k + h)
            diff = [sum((a - b) * k for a, b, k in zip(exp, H[i], V)) for V in dirs]
            if max(diff) >= 0:
                f += c0 * u**x * v**y * w**z0 * s**ll * d**k * e**h
        W[i] = f
    sol = {s: sp.solve(W[1], s)[0], e: sp.solve(W[2], e)[0]}
    assert sp.expand(sol[s] - 6 * u * u - 3 * u * v + 3 * w) == 0
    assert sp.expand(sol[e] - 3 * (d - 2 * m * u) * u - 6 * u * u - (m - 3) * w) == 0
    F = [sp.expand(W[i].subs(sol).subs(d, d + 2 * m * u)) for i in range(3, 7)]
    assert sp.diff(F[0], m) == sp.diff(F[1], m) == 0
    assert sp.diff(F[2], m) == 3 * v**2 - 12 * u * v
    assert sp.expand(sp.diff(F[3] + 2 * m * F[1], m) + 6 * v**2) == 0
    print("constant-dominated scaling PASS", flush=True)


# For the normal coordinates v,d in FLINT, use the exact x,y of B-HZERO.
a = z.a
odd = [2, 5, 7, 9, 11, 12] + [i for i in range(14, len(gs) - 1) if i % 2]


def shift(H):
    return sub(H, v=2 * z.v - z.x, d=2 * z.d - z.y)


def normal(f):
    return shift(z.cut(f))


def record(g, par=1):
    # At m=3, set all small target labels to zero after extracting the record.
    out = {}
    for ix, c in g.to_dict().items():
        k = sum(ix[i] for i in odd)
        assert k % 2 == par
        if k != par or ix[11] or any(ix[13:-1]):
            continue
        assert not ix[7]
        ex = ix[:7] + (0,) * (len(ix) - 8) + ix[-1:]
        out[ex] = (
            out.get(ex, 0) + c * 2 ** ix[8] * 8 ** ix[9] * (-3) ** ix[10] * 40 ** ix[12]
        )
    return ctx.from_dict(out)


def wt(f, weight):
    return z.top(f, list(weight[:7]) + [0] * (len(gs) - 8) + [weight[-1]])


def exceptional():
    u, v, d, w, s, e, _t = gs[:7]
    A = (2, 3, 2, 4, 5, 4, 6, 2)
    B = (0, 0, -2, 2, 0, 0, 0, 0)
    C = (1, 2, 1, 2, 3, 2, 4, 1)
    P, Q, J, G = map(normal, [z.Pa, z.Qa, z.Ja - u * a, z.Ga])
    R0, R1, R2 = map(normal, z.Ra)
    H = normal(z.H2)
    assert (
        record(H)
        == -120 * u * u - 120 * u * a + 80 * u + 6 * v * d - 20 * a * a + 40 * a + 24
    )
    assert record(normal(z.Ca).derivative(0)) == 120 * u + 60 * a - 40
    assert wt(P, A)[0] == 10 and wt(Q, A)[0] == 11
    for row, la, lb in zip([G, P, Q, J], [9, 10, 11, 15], [2, 2, 4, 6]):
        assert wt(row, A)[0] == la and wt(row, B)[0] == lb
    for row, cap in zip([z.ds, z.de, z.dt], [5, 4, 6]):
        assert wt(normal(row), A)[0] == cap
        assert wt(normal(row), C)[0] == cap - 2
    assert wt(Q.derivative(2), A)[0] <= 6
    assert wt(G.derivative(1), B)[0] <= 0
    assert wt(P.derivative(0), B)[0] <= 2
    assert wt(G.derivative(3), B)[0] <= 0

    def leading(f, p=1):
        return record(wt(f, A)[1], p)

    assert (
        leading(P.derivative(2), 0)
        == 7 * u**4 - 6 * u**2 * w - 15 * u * v**2 - 3 * w * w
    )
    assert leading(P.derivative(1)) == -72 * u * u * v - 30 * u * v * d + 48 * v * w
    assert leading(P.derivative(3)) == -40 * u**3 - 6 * d * (u**2 + w) + 24 * v * v
    assert record(wt(Q.derivative(1), B)[1], 0) == -3 * w * w
    assert record(wt(J.derivative(1), B)[1]) == 8 * w**3
    assert record(wt(wt(J.derivative(3), A)[1], B)[1]) == 24 * v * w * w
    assert (
        leading(R1)
        == 40 * u**3
        + 6 * u**2 * d
        + 60 * u * u * a
        + 40 * u * a * a
        - 24 * v * v
        - d * a * a
        - e * a
        + 8 * a**3
    )
    assert (
        leading(R0)
        == 120 * u * u * v
        + 18 * u * v * d
        + 120 * u * v * a
        + 12 * v * d * a
        + 40 * v * a * a
        - 8 * s * a
    )
    assert leading(R2, 0) == 6 * u * u * v - v * a * a - s * a
    # At d/v -> 1 in the M -> infinity chart, divide off the leading v powers.
    D = (2, 3, 3, 4, 5, 5, 6, 3)

    def arc(f, p=1):
        return sub(record(wt(f, D)[1], p), v=one, d=one)

    assert arc(H) == 6 - 20 * a * a
    assert arc(R0) == 4 * a * (52 * a * a + 20 * a + 3)
    assert arc(R2, 0) == a * a * (8 * a - 1)
    assert arc(normal(z.sa[0])) == -60 * a
    assert (
        sp.gcd(
            3 - 10 * alpha**2,
            -12 * alpha * (8 * alpha + 3) * (5 * alpha**2 + 4 * alpha + 1),
        )
        == 1
    )
    print("large S and exceptional arc PASS", flush=True)


def L(i):
    c = (z.u - 2 * z.A * z.k, z.A, zero)[i]
    num = z.RAT[i] - c * z.Cq
    assert not num % a
    return num // a


def compact():
    # No division by epsilon here.
    def phys(f):
        args = {"A": 2 * one, "k": -3 * one, "v": one / 3, "s": zero, "e": zero}
        return f.compose(
            *(
                args.get(n, zero if 7 <= i < len(gs) - 1 else g)
                for i, (n, g) in enumerate(zip(names, gs))
            )
        )

    x, y = gs[0], gs[2]
    assert (
        phys(z.Ga) == -40 * x**3 * y + 100 * x * x * y + 12 * x * y - y**3 - 10 * y / 3
    )
    assert phys(L(0)) == 20 * y * (6 * x + 2 * a - 5)
    assert phys(L(2)) == 60 * x * x + 40 * x * a - 100 * x + 8 * a * a - 100 * a / 3 - 6
    assert [phys(z.cut(row)) for row in z.sa] == [zero, 3 * y, zero]
    assert sp.gcd(30 * u * u - 50 * u - 3, 6 * u - 5) == 1
    print("physical compact pole PASS", flush=True)


def finite():
    def low(g, par=1):
        # As in record(), but with m indeterminate and S=E=alpha=0.
        out = {}
        for ex, c in g.to_dict().items():
            assert sum(ex[i] for i in odd) % 2 == par
            if sum(ex[i] for i in odd) != par or any(ex[4:8]) or any(ex[13:]):
                continue
            ix = ex[:4]
            out[ix] = (
                out.get(ix, 0)
                + sp.Rational(int(c.numerator), int(c.denominator))
                * 2 ** ex[8]
                * (2 * m + 2) ** ex[9]
                * (-3) ** ex[10]
                * (m - 3) ** ex[11]
                * 40 ** ex[12]
            )
        return sp.Poly.from_dict(
            {
                (*i, deg[0]): x
                for i, y in out.items()
                for deg, x in sp.Poly(y, m).terms()
            },
            u,
            v,
            d,
            w,
            m,
        ).as_expr()

    g = low(normal(z.Ga))
    j0 = low(normal(z.Ja - z.u * a))
    l1, l2 = low(shift(L(1))), low(shift(L(2)), 0)
    I = [g.diff(i) for i in (u, v, d, w)]
    b0 = 100 - 20 * m - 120 * u
    assert low(normal(z.sa[0])) == b0
    assert (
        sp.expand(
            g.diff(w) - 120 * u**2 + 2 * (100 - 20 * m) * u + 6 * v * d + 4 * m + 12
        )
        == 0
    )
    S = g.diff(w)
    x = (u, v, d)
    c = sp.Matrix([40, 8, 8])
    center = {u: (5 - m) / 6, v: 0, d: 0}
    assert sp.expand(S.subs(center) + 2 * (5 * m * m - 44 * m + 143) / 3) == 0
    assert sp.Poly(5 * m * m - 44 * m + 143, m).discriminant() < 0
    assert (c.T * sp.hessian(S, x).inv() * c)[0] == -sp.Rational(44, 3)
    assert sp.expand(j0.coeff(w, 3) + b0 / 3 - 8 * v - 8 * d) == 0
    q0 = sp.expand(j0.diff(w) + g * b0 / 40)
    q1 = sp.expand(v * (j0.diff(v) + g * l1 / 40) - d * (j0.diff(d) + g * l2 / 40))
    assert sp.groebner([*I, q0, q1], d, m, u, w, v, order="grevlex").contains(
        sp.Integer(1)
    )
    print("finite constant pole and large w PASS", flush=True)


if __name__ == "__main__":
    initial()
    t_dominant()
    exceptional()
    compact()
    finite()
