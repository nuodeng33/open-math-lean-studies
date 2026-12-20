"""Positive eighth-coefficient shear. Exact checks for SHEAR-AXIS.md."""

import sympy as sp
from cyl_base import L, cuts, normalize, order, u, y, z
from four_axis import leads, rows
from radial_six import upstream

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

R = sp.Rational


def shift(idx):
    from a_shift_high import S, a, ctx, l
    from a_vertical_degree import homogen, names, symbols

    d = leads(idx)
    P, D, W = rows(idx)
    X, Y = S[14], S[13]
    p = X - 4 * a
    H = X * Y - 4 * S[11] / 3
    A = 5 * p + 2 * X
    delta = D + A * P / 4
    V = W - l * A * P
    t, v = ctx.gen(1), ctx.gen(2)
    arg = list(ctx.gens())
    for j, q in (
        (8, 1),
        (6, X / 2),
        (5, Y / 2),
        (3, S[11] / 6),
        (4, S[12] / 2 - X * X / 8),
    ):
        arg[j + 7] += t * q
    arg[11] += v
    assert P.compose(*arg) == P - p * t
    assert delta.compose(*arg) == delta + 2 * v
    assert V.compose(*arg) == V + H * t / 2
    arg = list(ctx.gens())
    arg[6] = (X - t) / 4
    for f, coeffs in [
        (
            P,
            [
                (1, d / 2),
                (8, -2),
                (6, 14),
                (4, R(-35, 2)),
                (2, R(35, 8)),
                (0, R(-7, 64)),
            ],
        ),
        (delta, [(3, d), (1, 3 * d / 8), (8, -12)]),
        (V, [(4, d / 2), (2, 11 * d / 8), (9, 8)]),
    ]:
        q = sp.Poly(symbols(f.compose(*arg)), names[1])
        for j, (n, b) in enumerate(coeffs):
            r = sp.Poly(q.nth(j), names[3])
            assert r.degree() == n
            if hasattr(b, "monoms"):
                b = symbols(b)
            assert not sp.expand(r.LC() - b)
    w = names[6]
    F, G, T = [symbols(homogen(f, k)[0]) for f, k in ((P, 10), (delta, 12), (V, 13))]
    assert (
        sp.expand(G + 16 * w**2 * (14 * w**4 + 294 * w**3 + 525 * w**2 + 182 * w + 12))
        == 0
    )
    assert (
        sp.expand(T - 64 * w**2 * (126 * w**4 + 427 * w**3 + 280 * w**2 + 49 * w + 2))
        == 0
    )
    roots = sp.Poly(sp.cancel(T / w**2), w).intervals(eps=R(1, 10**12))
    assert len(roots) == 4
    for ((left, right), mult), (orient, lo, hi) in zip(
        roots,
        [(1, "-.94", "-.93"), (0, None, None), (1, "-5", "-4.99"), (-1, ".35", ".36")],
    ):
        assert mult == 1 and right < 0

        def sign(q, left=left, right=right):
            obj = sp.Poly(q, w)
            assert obj.count_roots(left, right) == 0
            return sp.sign(obj.eval(left))

        ratio = sp.cancel(-F / (4 * w))
        if not orient:
            assert sign(ratio) < 0
            continue
        assert sign(ratio) > 0 and sign(-F * T.diff(w)) == orient
        assert sign(-G) == sp.sign(R(lo)) == sp.sign(R(hi))
        for bound, sgn in (
            (min(R(lo) ** 2, R(hi) ** 2), 1),
            (max(R(lo) ** 2, R(hi) ** 2), -1),
        ):
            assert sign(G**2 - 4 * bound * ratio**3) == sgn
    print(
        "Shear, small-p expansions, three outer pairs and ordered height bounds checked."
    )


def thresholds(idx):
    m, n = normalize(idx)
    norm = sp.resultant(m, n.subs(y, -300), u)
    disc = sp.discriminant(m, u)
    q = sp.cancel(sp.discriminant(norm, L) / disc)
    assert not sp.fraction(q)[1].has(z)
    obj = sp.Poly(sp.cancel(q / (8 * z - 15) ** 54), z)
    root = obj.sqf_part()
    assert obj.monic() == sp.Poly(root.as_expr() ** 2, z).monic()
    cuts(
        root.as_expr(),
        [("-.31", "-.309"), ("-.297", "-.296")],
        (-R(33, 100), -R(26, 100)),
    )
    for v, expected in (("-.321", "4312"), ("-.3", "4132"), ("-.28", "1432")):
        assert order(m, n, v, -300) == expected
    print(
        "Three orders at y=-300. Neither four-root zone incurs the forbidden penalty."
    )


def growth(idx):
    H, p, l = sp.symbols("H p lambda")
    S = idx.names[7:22]
    K, ell = idx.names[0], idx.names[3]
    tau = idx.names[34]

    def row(q):
        return sp.expand(
            idx.gg.symbols(q)
            .subs(
                {
                    idx.names[6]: (S[14] - p) / 4,
                    idx.names[5]: (S[13] - H / p) / 4,
                    ell: K * l,
                }
            )
            .subs(S[11], 3 * (S[13] * S[14] - H) / 4)
        )

    B = row(idx.Ber)
    w, v, g, _ = sp.Poly(row(idx.gg.eqs[3]) / K**3, l).all_coeffs()
    assert w == 2 * H
    g0 = sp.expand(
        g.subs({idx.names[33]: 0, idx.names[32]: 0}).subs(tau, -K * B) - 3 * H * K / 2
    )
    assert g0.free_symbols <= {p, H, *S[3:]}
    for f, lo, hi in [(B, -3, 3), (g0, -3, 5), (v, -3, 3)]:
        q = sp.Poly(sp.expand(f * p ** (-lo)), p)
        assert q.degree() == hi - lo and q.TC() != 0
    print("Both powers of p in the uniform cut derivative bound checked.")


if __name__ == "__main__":
    old = upstream()
    shift(old)
    thresholds(old)
    growth(old)
