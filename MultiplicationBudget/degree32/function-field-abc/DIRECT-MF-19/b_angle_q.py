"""Physical q-dominant verification for B-ANGLE-Q.
Use MSOLVE_CMD as for b_angle_even.py."""

import b_angle_even as ev
import b_angles as ang
import sympy as sp
from flint import fmpz_mat, nmod_mat

u, v, w, s, t, d, e, o, alp = sp.symbols("u v w s t d e o alp")
p = [1, 0, 0, -1, u, 0, v, d, w, o - 3 * v, s, e, t]
q = [1]
for i in range(1, 30):
    q.append(sp.expand(-sum(q[i - j] * p[j] for j in range(1, min(12, i) + 1))))
mm = lambda n: sp.expand(sum(q[n - i] * q[i] for i in range(n + 1)))
A = 0
B = 2
k = 0
l = -3
h = 0
D = [1, 0, A, B, mm(4) - alp, 0, mm(6), mm(7) - 5 * alp]


def mul(A, B, i):
    return sp.expand(sum(a * B[i - j] for j, a in enumerate(A) if 0 <= i - j < len(B)))


def G(i):
    return sp.expand(q[i] - mul(D, p, i) - alp * mul(D, D, i - 4))


def G1(i):
    return sp.expand(G(i) - G(8) * p[i - 8])


def G2(i):
    return sp.expand(G1(i) - G1(10) * D[i - 10] - G1(11) * D[i - 11])


W6, W5 = [sp.expand(G2(i) - a * G2(12)) for i, a in [(14, A), (15, B)]]
C6 = -3 * (1 + v)
C5 = sp.expand(mul(D, [1, 0, 0, -3], 7) - d - B * (mul(D, [1, 0, 0, -3], 4) - u))
ML = mm(13) - 3 * mm(10)
M5 = sp.expand(W5 * C6 - C5 * W6)
F = [q[i] for i in (21, 22, 23, 25, 26)] + [q[27] - 3 * q[24], q[29]]

assert mm(9) == 4 - 2 * o
assert ML == 6 * d * v + 6 * d + 6 * o * u - 12 * u * v + 16 * u
assert sp.expand(M5.coeff(alp, 3) - 8 * C6) == 0


def minus():
    F1 = [f.subs({o: -18, v: -1}) for f in F]
    t0 = sp.solve(F1[0], t)[0]
    G = [sp.expand(f.subs(t, t0)) for f in F1[1:]]
    order = (u, d, w, s, e)
    wt = (1, 1, 2, 1, 2)

    def mon(wt, d):
        if not wt:
            yield ()
            return
        for j in range(d // wt[0] + 1):
            for m in mon(wt[1:], d - j * wt[0]):
                yield (j, *m)

    def deg(g):
        return sum(u * v for u, v in zip(wt, g))

    def eqs(G, n):
        f = [sp.Poly(p, *order).clear_denoms()[1].as_dict() for p in G]
        M = [m for m in mon(wt, n) if deg(m) % 3 == 0]
        idx = {m: i for i, m in enumerate(M)}
        rows = []
        for p in f:
            k = max(deg(m) for m in p)
            assert all(deg(m) % 3 == k % 3 for m in p)
            for delta in mon(wt, n - k):
                if (k + deg(delta)) % 3:
                    continue
                rows.append(
                    {
                        idx[tuple(i + j for i, j in zip(delta, m))]: int(c)
                        for m, c in p.items()
                    }
                )
        return M, rows

    assert F1[0].diff(t) == -40
    ms, rows = eqs(G, 18)
    assert len(ms) == 4330 and len(rows) == 7947
    A = nmod_mat(len(rows), len(ms), 65521)
    for i, row in enumerate(rows):
        for j, c in row.items():
            A[i, j] = c
    assert A.rank() == 4297
    keep = [i for i, m in enumerate(ms) if m[3] >= 7]
    assert len(keep) == 681
    loc = {j: i for i, j in enumerate(keep)}
    nn = [row for row in rows if any(j in loc for j in row)]
    short = fmpz_mat(len(nn), len(keep))
    for i, row in enumerate(nn):
        for j, c in row.items():
            if j in loc:
                short[i, loc[j]] = c
    K, n = short.nullspace()
    assert n == 33 and (short * K).is_zero() and K.rank() == 33
    print("minus 18 PASS", flush=True)


U = (u, d, w, s, e, t)
W = (1, 1, 2, 1, 2, 3)
M = sp.expand(M5.subs({o: 2, alp: -ML.subs(o, 2) / 20}))


def split(P):
    p = sp.Poly(sp.expand(P.subs(o, 2)), *U)
    D = {}
    for m, c in p.terms():
        k = sum(i * j for i, j in zip(m, W))
        D[k] = D.get(k, 0) + c * sp.prod(x**i for x, i in zip(U, m))
    return D


eq = [split(f) for f in [*F, M]]
top = [a[max(a)] for a in eq]


def charts():
    pr = 65521
    ev.unit([*[f.subs(o, 2) for f in F], M], (t, e, s, w, d, u, v))
    ev.first()
    for nm, su in [("u", {u: 1}), ("w", {u: 0, w: 1})]:
        ev.unit(
            [f.subs(su) for f in top[:-1]],
            [a for a in [s, v, e, d, t, w, u] if a not in su],
        )
    z, b, x = ang.z, ang.b0, ang.C
    K = -sp.Rational(10, 3) + 6 * x + 4 * z - 3 * z * x + x**3 / 3 - 3 * x**2 - b
    system = [*(ang.M * sp.Matrix([1, x])), sp.expand(3 * K)]
    assert sp.groebner(
        [*system, sp.Matrix(system).jacobian([z, b, x]).det()],
        z,
        b,
        x,
        modulus=pr,
        order="grevlex",
    ).contains(sp.Integer(1))
    assert 3254374400 % pr
    ev.angular()
    print("projective charts PASS", flush=True)


def tail():
    x, y, r, j, a = sp.symbols("x y r j a")
    G = sp.expand(sum(q * f.subs(o, 2) for q, f in zip((t, e, s, w, d, v, u), F)))
    phi = sp.expand(
        sum(
            c * sp.prod(z**k for z, k in zip([u, v, w, s, t, d, e], m)) / sum(m)
            for m, c in sp.Poly(G, u, v, w, s, t, d, e).terms()
        )
    )
    sub = {
        v: x - 1,
        d: y + 2 * u,
        e: j + 3 * u * (4 * u + y) - 3 * w,
        s: r + 3 * u * x - 15 * u - 3 * y,
        o: 2,
    }
    ff = sp.expand(phi.subs(sub).subs(w, a - u**2))

    g = ff.diff(t)
    phi0 = ff.subs(t, 0)
    assert all(
        sp.expand(phi.diff(q) - f.subs(o, 2)) == 0
        for q, f in zip((t, e, s, w, d, v, u), F)
    )
    assert (
        sp.expand(
            g
            - (
                -40 * a * u
                - 6 * a * x * y
                + 2 * j * r
                - 40 * u**3 * x
                + 240 * u**3
                + 60 * u**2 * y
                + 5 * x**3
                - 20 * x**2
                + 22 * x
                - y**3
                - 4
            )
        )
        == 0
    )
    for i, k in [
        (j, (4, 1, 0)),
        (r, (4, 0, 1)),
        (a, (3, 1, 1)),
        (x, (5, 0, 1)),
        (y, (5, 1, 0)),
        (u, (5, 1, 0)),
    ]:
        for mon, c in sp.Poly(phi0.diff(i), u, a, x, y, r, j).terms():
            u0, a0, x0, y0, r0, j0 = mon
            ex = (u0 + 2 * a0 + r0 + j0 - k[0], x0 + r0 - k[1], y0 + j0 - k[2])
            vals = [
                sum(a * b for a, b in zip(ex, v))
                for v in [(4, 0, 4), (4, 6, 4), (4, 6, 7)]
            ]
            assert max(vals[: (2 if i == u else 3)]) <= 0
    eqs = [
        40 + 6 * x * y,
        6 * a * y + 40,
        6 * a * x - 60 + 3 * y * y,
        40 * a + 120 * x - 720 - 120 * y,
    ]
    assert sp.groebner(eqs, x, y, a, modulus=65521).contains(sp.Integer(1))
    assert sp.groebner(
        [g, *[g.diff(i) for i in [u, x, y, a, r, j]]], u, x, y, a, r, j, modulus=65521
    ).contains(sp.Integer(1))
    print("tail PASS", flush=True)


if __name__ == "__main__":
    tail()
    charts()
    minus()
