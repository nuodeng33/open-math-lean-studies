"""Exact endpoint identities for EVERY-LINE-32. Run with Python -B."""

import sympy as sp

from vertical_lines32 import a, c, chart, l, leading, signs


def check():
    F, G, J = chart()
    h, k, b, r, d = c[9:14]
    p, q, v, w, z = sp.symbols("p q v w z")
    m = q * (8 * l * l - 6 * a - c[2]) - 2 * w
    g_10 = G - v * F
    j_10 = J + m * F / 2
    j_12 = J + m * G / 2
    _f, g, j = [leading(t, wt) for t, wt in zip((F, G, J), (10, 12, 13))]
    assert leading(g_10, 12) == g and leading(j_10, 13) == j
    assert sp.expand(leading(j_12, 14) - q * (4 - 3 * a) * g) == 0
    signs(
        sp.cancel(g / a),
        [sp.diff(g, a), j],
        [
            ("-12.99499", "-12.99498", "--"),
            ("-1.38510", "-1.38509", "++"),
            ("-.43392", "-.43391", "--"),
            ("-.14923", "-.14922", "++"),
            ("-.03678", "-.03677", "--"),
        ],
    )

    def head(poly, weight, deg, expected, eta=1, n=1):
        # l=eta L^n, a=z L^weight. Highest power of L only.
        coeff = 0
        for (i, jj), val in sp.Poly(poly, a, l).terms():
            power = weight * i + n * jj
            assert power <= deg, (power, deg)
            if power == deg:
                coeff += val * z**i * eta**jj
        assert sp.expand(coeff - expected) == 0, sp.expand(coeff - expected)

    head(g_10, -7, 3, 12 * z - 2 * h)
    head(j_10, -7, 4, 16 * z - 6 * h)
    head(j_12, -7, 5, 4 * q * (12 * z - 2 * h))
    head(j_12.subs(q, 0), -7, 4, 16 * z - 6 * h)
    print("Leading c10 and c12 lines verified.")
    A = 4 * a - 2 * p
    B = 12 * a * (l * l + a) - 2 * v
    C = 4 * a * (4 * l**3 - 18 * a * l - c[2] * l) + m
    delta = {c[8]: c[8] + z, k: k + p * z, b: b + q * z, r: r + v * z, d: d + w * z}
    for t, u in zip((F, G, J), (A, B, C)):
        assert sp.expand(t.xreplace(delta) - t - z * u) == 0
    D, T, V = [sp.expand(t) for t in (A * G - B * F, A * J - C * F, B * J - C * G)]
    assert sp.Poly(D, a).LC() == 448
    assert sp.expand(B.subs(a, p / 2) - (6 * p * l**2 + 3 * p**2 - 2 * v)) == 0
    D0, T0 = leading(D, 14), leading(T, 15)
    assert (
        sp.expand(D0 - 32 * a**3 * (14 * a**4 + 294 * a**3 + 525 * a**2 + 182 * a + 12))
        == 0
    )
    assert (
        sp.expand(T0 + 128 * a**3 * (126 * a**4 + 427 * a**3 + 280 * a**2 + 49 * a + 2))
        == 0
    )
    signs(
        sp.cancel(D0 / a**3),
        [sp.diff(D0, a), T0],
        [
            ("-19.06910", "-19.06909", "++"),
            ("-1.49720", "-1.49719", "--"),
            ("-.34726", "-.34725", "++"),
            ("-.08646", "-.08645", "--"),
        ],
    )
    print("Four nonzero angular ends of c8 verified.")
    head(D, 1, 11, -24 * z * (p - 16 * z**2))
    head(T, 1, 12, -32 * z * (p + 8 * z**2))
    head(D, -7, 3, -4 * p * (6 * z - h))
    head(T, -7, 4, -4 * p * (8 * z - 3 * h))
    D, T, V = [t.subs(p, 0) for t in (D, T, V)]
    head(D, 0, 8, 8 * z * (48 * z**2 + v))
    head(T, 0, 10, -32 * z * q)
    head(T.subs(q, 0), 0, 9, -256 * z**3)
    head(D, -7, 1, 4 * v * (2 * z - h))
    head(V, -7, 5, -16 * q * (6 * z - h))
    head(V.subs(q, 0), -7, 4, -4 * v * (8 * z - 3 * h))
    print("p nonzero and (p=0, v nonzero) inner expansions verified.")
    D, T = D.subs(v, 0), T.subs(v, 0)
    H = sp.cancel(D / (4 * a))
    assert sp.expand(H - G + 3 * (l * l + a) * F) == 0
    assert sp.expand(H.subs(a, 0) - (4 * h * l**3 + 6 * k * l * l - 2 * r)) == 0
    assert sp.expand(sp.diff(H, l).subs(a, 0) + 6 * l * F.subs(a, 0)) == 0
    assert sp.expand(sp.diff(H, a).subs(a, 0) + 12 * h * l + 3 * F.subs(a, 0)) == 0
    hess = sp.hessian(H, (a, l)).subs({k: 0, a: 0, l: 0})
    assert hess.det() == -36 * h**2
    for eta in (-1, 1):
        head(D, -5, 1, 16 * z * (24 * z**2 + eta * h), eta, 2)
        head(T, -5, 15, -32 * z * q, eta, 2)
        head(T.subs(q, 0), -5, 11, 8 * z * w, eta, 2)
        head(T.subs({q: 0, w: 0}), -5, 3, -8 * z * (32 * eta * z**2 - h), eta, 2)
    print("p=v=0, both signs, finite axial singularities verified.")


if __name__ == "__main__":
    check()
