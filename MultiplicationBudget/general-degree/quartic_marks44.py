"""Two linear systems and the quintic for the degree-44 quartic limit."""

import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions.")
a, b, c, d, e, f3, f2, j, jj, A, C, u, y = sp.symbols("a b c d e f3 f2 j jj A C u y")
h = -sp.Rational(1, 3)
P = A * u + C
B = 2 * a * a - b - C + (a - A) * u
D = u * u - 4 * P
J = (u * B - y * D) / 2
K = (B * B - y * y * D) / 4
a3 = f3 + (a + u) * b - J
a2 = f2 + (a + u) * c - K
M = [x + (a + u) * y for x, y in zip(sp.symbols("m0:4"), sp.symbols("n0:4"))]
N = [x + (a + u) * y for x, y in zip(sp.symbols("r0:4"), sp.symbols("s0:4"))]
c0 = M[3] - h * B - j * u - 2 * P
c1 = M[2] - j * B - J - h * a3
c2 = M[1] - j * a3 - a2
d0 = N[3] - u * jj - h * (2 * j + u)
d1 = N[2] - B * jj - h * c0 - j * j - j * u - P
d2 = N[1] - j * c0 - c1 - jj * a3
first = sp.expand(c2 - (B - y * u) / 2 * c0 - y * c1)
second = sp.expand(d2 - (B - y * u) / 2 * d0 - y * d1)

alpha, lam, ell = sp.symbols("alpha lam ell")
g = 1 + 7 * lam / 3
tg = 1 - lam / 3
parts = [
    B * ell
    + J * g
    + a3 * tg
    + alpha * (c0 * jj + d0 * j + d1)
    + 2 * lam * (c0 * j + c1),
    u * ell
    + 2 * P * g
    + B * tg
    + alpha * (2 * j * jj + u * jj + d0 * h)
    + 2 * lam * (j * j + u * j + P + c0 * h),
    2 * ell + u * (tg + g) + alpha * 2 * h * jj + 2 * lam * h * (2 * j + u),
    2 * tg + 2 * lam * h * h,
]


def coefficient_check():
    # Re-derive the identities from a single product written in symmetric coordinates.
    t, Y = sp.symbols("t Y")
    k, n = sp.symbols("k n")
    A1, A2, B1, P0, ys, Z0, Z1, S0, S1 = sp.symbols("A1 A2 B1 P0 ys Z0 Z1 S0 S1")
    gg = 1 + sp.Rational(7, 3) * k * n
    tg0 = gg + n * h * k + k * h * n - 2 * k * n
    H = t * t + Y * k * t + Y**2 * n * t + Y**3 * gg
    T = (
        t**3
        + Y * k * (h * t * t + j * t)
        + Y**2 * (n * (h * t * t + j * t) + k * k * jj * t)
        + Y**3 * (tg0 * t + ell)
    )
    layer1 = k * Y + n * Y**2
    layer2 = k**2 * Y**2
    DD = u * u - 4 * P0
    terms = [
        (2 * T + u * H + B1 * t + S0 * layer1 + S1 * layer2) / 2,
        (H + ys * t + Z0 * layer1 + Z1 * layer2) / 2,
    ]
    poly = sp.Poly(
        sp.expand(terms[0] ** 2 - DD * terms[1] ** 2 + A1 * T + A2 * H), Y, t
    )
    J0 = (u * B1 - ys * DD) / 2

    assert sp.expand(poly.coeff_monomial(t**4) - P0 - B1) == 0
    calc1 = [
        (B1 * S0 - DD * ys * Z0) / 2 + j * A1 + A2,
        j * B1 + J0 + h * A1 + (u * S0 - DD * Z0) / 2,
        h * B1 + j * u + 2 * P0 + S0,
        2 * j + (1 + h) * u,
        2 * h,
    ]
    calc2 = [
        j * S0 + (u * S0 - DD * Z0) / 2 + jj * A1 + (B1 * S1 - DD * ys * Z1) / 2,
        B1 * jj + h * S0 + j * j + j * u + P0 + (u * S1 - DD * Z1) / 2,
        u * jj + h * (2 * j + u) + S1,
        2 * jj + h * h,
        0,
    ]
    for m0, (l0, l1) in enumerate(zip(calc1, calc2, strict=True), 1):
        assert sp.expand(poly.coeff_monomial(Y * t**m0) - k * l0) == 0
        assert sp.expand(poly.coeff_monomial(Y**2 * t**m0) - n * l0 - k * k * l1) == 0
    ct = (
        A1 * ell
        + A2 * gg
        + k**3 * (S0 * S1 - DD * Z0 * Z1) / 2
        + k * n * (S0**2 - DD * Z0**2) / 2
    )
    assert sp.expand(poly.coeff_monomial(Y**3) - ct) == 0
    base = {S0: c0, S1: d0, P0: P, A1: a3, A2: a2, B1: B, ys: y}
    for r0, term in enumerate(parts, 1):
        value = sp.expand(poly.coeff_monomial(Y**3 * t**r0))
        # The first positive slot uses the first-order crossed constant.
        value = value.subs({Z0: (u * S0 - 2 * c1) / DD, Z1: (u * S1 - 2 * d1) / DD})
        value = sp.cancel(value).subs(base)
        assert sp.expand(value - term.subs({alpha: k**3, lam: k * n})) == 0
    assert (
        sp.expand(
            gg
            - n * (h * k - k)
            - k * (h * n - n)
            + 2 * (h * k - k) * (h * n - n)
            - 1
            - 77 * k * n / 9
        )
        == 0
    )
    print("Original one-product expansion through order three passed.")


def exact_shape():
    t = sp.Symbol("t")
    G = t**5 - t**4 + t**3 / 2 + t / 16 - sp.Rational(1, 32)
    F, R = sp.div(t**11, G, t)
    assert R.expand().coeff(t, 4) == 0
    r, s = [R.expand().coeff(t, q) for q in [3, 2]]

    def solve1(lead, source, second=False):
        e0, e1, e2, e3, k = sp.symbols("e0 e1 e2 e3 k")
        Gi = lead + e0 + e1 * t + e2 * t * t + e3 * t**3
        Fi, Ri = sp.div(source - F * Gi, G, t)
        req = Ri - r * k * t
        if not second:
            req -= r * h * t * t + s * t
        rows = [req.expand().coeff(t, k) for k in [1, 2, 3, 4]] + [
            Fi.expand().coeff(t, 4) - 2 * k - (h * h if second else sp.Rational(2, 3))
        ]
        X, Y = sp.linear_eq_to_matrix(rows, [e0, e1, e2, e3, k])
        assert X.det() != 0
        sol = dict(zip([e0, e1, e2, e3, k], X.inv() * Y))
        return Fi.subs(sol), Gi.subs(sol), sol[k], X.det()

    f1, g1, j0, det = solve1(2 * t**4 / 3, 0)
    f22, g2, j2, d2 = solve1(0, -f1 * g1, True)
    assert det == d2
    print("First matrix determinant", det)
    f30 = sp.Poly(sum(k * t**i for i, k in enumerate(sp.symbols("f0:5"))), t)
    g30 = sp.Poly(sum(k * t**i for i, k in enumerate(sp.symbols("g0:4"))), t)
    f, g = f30.as_expr(), g30.as_expr()
    y3 = (
        F * g
        + G * f
        + alpha * (f1 * g2 + f22 * g1)
        + 2 * lam * f1 * g1
        + r * ((1 - lam / 3) * t + ell)
        + s * (1 + 7 * lam / 3)
    )
    yrow = [y3.expand().coeff(t, n) for n in range(10)] + [
        g30.nth(3) - 2 - 4 * lam / 3,
        f30.nth(3) - g30.nth(3) - 2 * ell + 2 * alpha * j2 / 3 + 4 * lam * j0 / 3,
    ]
    X, _ = sp.linear_eq_to_matrix(
        yrow, [*sp.symbols("f0:5"), *sp.symbols("g0:4"), alpha, lam, ell]
    )
    assert X.det() != 0
    print("Second matrix determinant", X.det())
    repl = {
        a: -1,
        b: sp.Rational(1, 2),
        c: 0,
        d: sp.Rational(1, 16),
        e: -sp.Rational(1, 32),
        f3: F.expand().coeff(t, 3),
        f2: F.expand().coeff(t, 2),
        j: j0,
        jj: j2,
    }
    for name, p0 in [("m", f1), ("n", g1), ("r", f22), ("s", g2)]:
        repl.update(
            {z: p0.expand().coeff(t, k) for k, z in enumerate(sp.symbols(name + "0:4"))}
        )
    return repl


def symbolic():
    assert sp.degree(first, y) == 2 and sp.degree(second, y) == 1
    assert sp.expand(first.coeff(y, 2) + 11 * D / 12) == 0
    assert sp.degree(first, u) <= 2 and sp.degree(second, u) <= 2
    for eq in [first, second]:
        assert sp.degree(sp.expand(eq.subs(y, a - A)), u) <= 1
    for term in parts:
        assert sp.degree(sp.expand(term), u) <= 1 and sp.expand(term).diff(y) == 0
    _p1, p2, p3, p4 = (sp.Poly(f, u) for f in parts)
    assert p3.nth(1) == 2 + 4 * lam / 3
    assert sp.expand(p3.nth(0) - 2 * ell + 2 * alpha * jj / 3 + 4 * lam * j / 3) == 0
    assert sp.expand(p4.nth(0) - 2 + 4 * lam / 9) == 0
    assert p2.nth(0).diff(C) == 1 + 77 * lam / 9 and p2.nth(0).diff(A) == 0
    assert p2.nth(1).diff(A) == 1 + 77 * lam / 9 and p2.nth(1).diff(C) == 0
    print("Two mark equations and four affine slots passed.")


def positions(ss):
    for count, (A0, C0) in enumerate(
        [(1, 0), (2, 1), (-4, -1), (1, -1), (-1, 0), (0, 0)]
    ):
        vals = {**ss, A: sp.Rational(A0, 2), C: sp.Rational(C0, 2)}
        f, g = [eq.subs(vals) for eq in [first, second]]
        f, g = (sp.Poly(q, y) for q in [f, g])
        r = sp.Poly(sp.resultant(f.as_expr(), g.as_expr(), y), u)
        assert r.degree() == 5 and r.gcd(r.diff()).degree() == 0
        assert r.gcd(sp.Poly(g.nth(1), u)).degree() == 0
        delta = sp.Poly(D.subs(vals), u)
        valid = []
        for (lo, hi), k in r.intervals(eps=sp.Rational(1, 10**10)):
            assert k == 1
            if min(delta.eval(lo), delta.eval(hi)) > 0:
                assert delta.count_roots(lo, hi) == 0
                valid.append((lo, hi))
            else:
                assert max(delta.eval(lo), delta.eval(hi)) < 0
        print(
            "A,C",
            vals[A],
            vals[C],
            "real",
            len(r.intervals()),
            "positive split",
            len(valid),
            flush=True,
        )
        assert len(valid) == count


if __name__ == "__main__":
    coefficient_check()
    symbolic()
    positions(exact_shape())
