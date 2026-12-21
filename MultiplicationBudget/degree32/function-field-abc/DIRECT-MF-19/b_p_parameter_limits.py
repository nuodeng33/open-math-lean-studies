"""Projective odd part, the second angular layer, and the constant pole."""

import sympy as sp
from b_p_parameter import (
    M5,
    S0,
    S1,
    S2,
    Frest,
    G,
    J,
    L,
    P,
    Q,
    a,
    cols,
    d,
    e,
    head,
    m,
    phi,
    prime,
    q7,
    r0,
    r1,
    r2,
    s,
    sv,
    t,
    u,
    unit,
    v,
    variables,
    w,
)

H = [1, 1, 2, 2, 3, 1, 2, 1, 1]


def faces(p, weights):
    ps = sp.Poly(p, *variables)
    return {
        tuple(sum(i * j for i, j in zip(mon, wt)) for wt in weights)
        for mon in ps.monoms()
    }


def checks():
    # Maxima for the first odd exception: m << d/N^2, e << d*N^2.
    assert M5.coeff(a, 3) == 24 * (d - v)
    assert q7.coeff(a, 2) == -20
    for j, lev in ((0, 7), (1, 5), (2, 2)):
        # source u,v,w,s,t,d,e,a,m. D is log |d|, T is log N.
        supp = faces(
            M5.coeff(a, j), ([2, 3, 4, 5, 6, 0, 2, 0, -2], [0, 0, 0, 0, 0, 1, 1, 0, 1])
        )
        for i, k in supp:
            assert k <= 1 and i + 2 * k <= lev + 3 and i + 3 * k <= lev + 3
            if j == 1 and i + 3 * k == lev + 3:
                assert not sp.expand(
                    head(M5.coeff(a, j), [2, 3, 4, 5, 6, 3, 5, 0, 1])[1].subs(
                        {s: 0, e: 0}
                    )
                )
    # common seventh-degree angular potential
    weights = [H, [2, 3, 4, 5, 6, 2, 4, 3, 0], [2, 2, 4, 4, 6, 2, 4, 2, 2]]
    assert head(phi, weights[1])[0] <= 15
    assert head(phi, H)[0] == 7
    assert all(sp.expand(r.diff(w) + 2 * ss) == 0 for r, ss in zip((r0, r1, r2), sv))
    assert all(sp.Poly(row, d, e, m, a).total_degree() <= 1 for row in [phi, G, Frest])
    for row, cap in zip((q7, r0, r1, r2), (2, 3, 3, 3)):
        assert head(row, H)[0] == cap
    # Terms of G which survive on some N>1 ray, with L from 1 to N.
    gmain = (
        -240 * u**4
        + 120 * u**2 * w
        - 40 * u**3 * v
        - 40 * u**3 * d
        - 6 * (u**2 + w) * v * d
        + 15 * d * v**2
        + (5 + m) * v**3
        + m * (-200 * u**3 - 60 * u**2 * v + 40 * u * w)
    )
    tailg = sp.expand(G - gmain)
    assert not G.has(a)
    assert head(P.diff(a), [2, 2, 4, 4, 6, 2, 4, 2, 2])[0] <= 6
    assert head(P.diff(a), [1, 2, 2, 3, 4, 1, 2, 1, 0])[0] <= 4
    # t chart: L from 1 to R, D >= 1,L^2/R, m <= RD/L^2.
    # Scale a by R^4 L D / max(R^3,R^2L^2).
    for k in (0, 1, 2):
        R = 2
        T = max(3 * R, 2 * R + 2 * k)
        D = max(0, 2 * k - R)
        weight = [
            R,
            R + k,
            2 * R,
            2 * R + k,
            T,
            R + D,
            2 * R + D,
            4 * R + k + D - T,
            R + D - 2 * k,
        ]
        assert head(tailg, weight)[0] < 4 * R + k + D
        for pol, degree in (
            (G, 4 * R + k + D),
            (Q, 2 * R + k + T),
            (P, 2 * R + D + T),
            (Frest, 4 * R + k + D + T),
        ):
            assert head(pol, weight)[0] <= degree
    assert head(Q, [0, 0, 0, 0, 0, 1, 1, 1, 1])[0] == 0
    print("exceptional quotient and t-pole support checks PASS", flush=True)


def run(name, eqs, vs, ch):
    unit(name, [f.subs(ch) for f in eqs], [var for var in vs if var not in ch])


def angles():
    q, r6, r5, r3, F, ss0, ss1, ss2 = [
        head(g, H)[1] for g in (q7, r2, r1, r0, phi, S0, S1, S2)
    ]
    grad = [F.diff(g) for g in cols]
    # L=1
    for case, cs in [("u", {u: 1}), ("w", {u: 0, w: 1})]:
        run(
            "ordinary " + case,
            grad + [q, r6 * ss1 - r5 * ss2, r3 * ss2 - r6 * ss0, r5 * ss0 - r3 * ss1],
            [e, d, t, s, w, v, u, a, m],
            cs,
        )

        def oddpart(g):
            return sp.expand(g - g.subs({m: 0, d: 0, e: 0}))

        f1 = oddpart(F)
        rx, rr1, rr0 = map(oddpart, (q, r5, r3))
        for name, ss in [("m", {m: 1}), ("d", {m: 0, d: 1}), ("e", {m: 0, d: 0, e: 1})]:
            ch = ss | cs
            eqs = [f1.diff(y0) for y0 in cols]
            if name != "e":
                eqs += [
                    rx,
                    r6 * ss1 - rr1 * ss2,
                    20 * m * r6 - rr0 * ss2,
                    20 * m * rr1 - rr0 * ss1,
                ]
            run("large D " + case + name, eqs, [e, d, t, s, w, v, u, m, a], ch)

    # L>1
    def select(f):
        ps = sp.Poly(f, *variables)
        den = [0, 1, 0, 1, 0, 0, 0, 0, -2]
        return sp.expand(
            sum(
                c * sp.prod(q**n for q, n in zip(variables, pw))
                for pw, c in ps.terms()
                if sum(i * j for i, j in zip(den, pw)) == 1
            )
        )

    G2 = select(F.subs(a, 0))
    for nm, w1 in [("u", {u: 1}), ("w", {u: 0, w: 1})]:
        for nr, co in [("1", {v: 1}), ("2", {v: 0, s: 1})]:
            for nd, ds in [
                ("b", {}),
                ("m", {m: 1}),
                ("d", {m: 0, d: 1}),
                ("e", {m: 0, d: 0, e: 1}),
            ]:
                F0 = G2 if nd == "b" else sp.expand(G2 - G2.subs({m: 0, d: 0, e: 0}))
                run(
                    "large L " + nm + nr + nd,
                    [F0.diff(y0) for y0 in cols],
                    [v, t, s, w, u, d, e, m],
                    w1 | co | ds,
                )
    print("all noncollapsed angular charts PASS", flush=True)


def deep_t():
    gh = head(G, H)[1]
    j0 = head(J, H)[1]
    for typ, base, extra in [
        ("f", gh, [j0.diff(w).subs(a, 0) + gh * (-m / 2 - 3 * u)]),
        ("i", gh - gh.subs({d: 0, m: 0}), [m - 1]),
        ("d", gh - gh.subs({d: 0, m: 0}), [d - 1, m]),
    ]:
        run(
            "t, large u " + typ,
            [base.diff(y0) for y0 in (u, v, d, w)] + extra,
            [w, v, d, m],
            {u: 1},
        )
    base = {u: (5 - m) / 6, d: 0, v: 0, w: 0}
    gn = [sp.factor(G.diff(coord).subs(base)) for coord in (w, u, v, d)]
    assert (
        sp.gcd(sp.cancel(gn[0] * 27), sp.cancel((gn[2] - gn[3]) * 27), modulus=prime)
        == 1
    )
    # finite even data
    gd = G.diff(d)
    gm = G.diff(m)
    for name, base, rr in [("i", gm + d * gd, [gd, gm]), ("d", gd, [gd])]:
        unit("t, large d " + name, rr + [base.diff(k) for k in (u, v, w)], [u, v, d, w])

    def cut(q):
        return sp.expand(q.subs({a: 0, s: 0, e: 0}))

    A0 = [cut(G.diff(y0)) for y0 in (u, v, d, w)]
    cc = cut(Frest.diff(w) + G * (100 - 20 * m - 120 * u - 20 * a) / 40)
    B0 = [cut(Frest.diff(y0) + G * k / 40) for y0, k in zip((u, v, d), L)]
    ss = [cut(k) for k in sv]
    unit(
        "finite t pole",
        A0
        + [cc]
        + [
            sp.expand(ss[i] * B0[j] - ss[j] * B0[i])
            for i, j in ((0, 1), (0, 2), (1, 2))
        ],
        [u, v, d, w, m],
    )
    print("constant poles PASS")


if __name__ == "__main__":
    checks()
    angles()
    deep_t()
