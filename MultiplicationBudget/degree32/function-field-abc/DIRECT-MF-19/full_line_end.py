"""Exact checks for FULL-LINE-END.md. Run python -B full_line_end.py."""

import sympy as sp
from constant_poles import F3, F5, F6, finite
from division import B as labels
from small_constant import (
    A9,
    G,
    Gf,
    H,
    J,
    M,
    S,
    a,
    b,
    dr,
    gg,
    jj,
    k,
    names,
    one,
    split,
    star,
    substitute,
    uu,
    vv,
    x,
    y,
)

if not __debug__:
    raise RuntimeError("Assertions required.")


def slopes():
    # As in small_constant, (a,b,x,y) represent (x,y,p,beta).
    # Here impose m=-3 p beta and H=1 only after computing the first jets.
    def at(f):
        return substitute(f, z=-3 * M).subs({"eta": 1})

    assert not Gf[0] and not star(H[0])
    assert not any(star(H[0].derivative(i)) for i in (3, 4, 5, 11))
    assert [f.derivative(names.index("s1")) for f in finite + [k]] == [
        0,
        0,
        -1,
        0,
        0,
        0,
        0,
        0,
    ]
    for f, n in ((F6, 4), (F5, 4), (F3, 4), (G, 5), (J, 5)):
        split(f, n)  # Asserts the weight bound for all monomials.
    d = M
    a9 = at(A9)
    A, B = (a + 3 * x) / 4, (b + 3 * y) / 4
    k1 = star(split(k, 1)[1])
    dt = -8 * at(k1 - uu - vv - dr / 2) / 3
    # All H_i,P_i here are multiplied by d^2 p / lambda^2.
    P5 = -d * at(gg)
    P3 = 2 * at(4 * d * jj - (a + x) * d * gg / 8)
    H6 = -2 * a9 * x**2 * at(uu)
    H5 = -2 * a9 * d * at(vv) + P5
    H3 = B * H6 + A * (H5 - P5) + P3 + 3 * a9 * x * d * dt / 4

    def dp(f):
        # p times the derivative at fixed d, correcting for the extra p.
        return x * f.derivative(13) - y * f.derivative(12) - f

    assert dp(H3) == B * dp(H6) + A * dp(H5)
    for idx, target in ((3, d**2 * x), (5, 0)):
        i = names.index("s" + str(idx))
        assert P3.derivative(i) == H3.derivative(i) == target
        assert not H6.derivative(i)
        assert P5.derivative(i) == H5.derivative(i) == (0 if idx == 3 else d**2 * x)
    print("Tangency and the S3 pivot OK.")

    # D = (p H_5' - beta H_6')/beta. Delta_i is divided by lambda^2.
    dflag = (dp(H5) - y * dp(H6) / x) / y
    delta5 = (H5 + y * dflag / 2) / (d**2 * x)
    delta6 = (H6 + x * dflag / 2) / (d**2 * x)
    data = [
        one,
        0 * one,
        a,
        b,
        S[12],
        3 * (a * b + d) / 4,
        S[10],
        S[9],
        S[8],
        S[7],
        S[6],
        S[5],
    ]
    root = [one]
    for i in range(1, 12):
        root.append((data[i] - sum(root[j] * root[i - j] for j in range(1, i))) / 2)
    assert -2 * root[9] == a9
    assert delta6 == 2 * root[10] + a9 * labels[14]
    assert delta5 == 2 * root[11] + a9 * (labels[13] - a)
    print("Both small-root leading cancellations OK.")


def geometry():
    x, y, z, p, beta, lam = sp.symbols("x y z p beta lambda")
    a, b = (x - p) / 4, (y - beta) / 4
    A, B = x - 3 * a, y - 3 * b
    m = 3 * x * y - 4 * z
    W3 = z - 2 * a * y - 2 * b * x + 6 * a * b
    assert (
        sp.expand(
            W3 - (2 * z - x * y) / 4 - (B * p + A * beta) / 2 + (m + 3 * p * beta) / 8
        )
        == 0
    )
    coeff = (2 * z - x * y) / 4
    assert (
        sp.expand(
            2 * coeff + y * x / 2 + x * y / 2 - (2 * z - x * y) - 3 * x * y / 4 - m / 4
        )
        == 0
    )

    # S1 variation. Hold the old rows fixed on the displaced solution.
    dg, dj = sp.symbols("dg dj")
    dG = sp.solve(2 * dg - (1 - 3) * (-p), dg)[0]
    dJ = sp.solve(dj + (x + p) * p / 4, dj)[0]
    dP5, dP3 = sp.cancel(-2 * lam * dG / p), sp.cancel(2 * lam * dJ / p)
    assert dP5 == -2 * lam and dP3.diff(p) == -lam / 2
    Wp = sp.Matrix([sp.Rational(1, 2), -beta / (2 * p), B / 2 - A * beta / (2 * p)])
    V = sp.Matrix([p, beta, B * p + A * beta])
    U = sp.Matrix(sp.symbols("u6 u5 u3"))
    N = U[2] - A * U[1] - B * U[0]
    L = U[1] - beta * U[0] / p
    dD = lam * p * L / (2 * beta * N)
    col = dD * Wp + sp.Matrix([0, 0, -lam / 2])
    assert sp.cancel(sp.Matrix.hstack(col, U, V).det()) == 0
    assert sp.cancel(dP5 + beta * dD / 2 + 2 * lam - lam * p * L / (4 * N)) == 0
    print("Limiting ray, Q and S1 variation OK.")


def cuts():
    w, x, y, r14, r13, v = sp.symbols("w x y r14 r13 v")
    low = 1 - w * v + (x - w * r14) * v**2 + (y - w * r13) * v**3
    iv = sp.series(low ** sp.Rational(-1, 2), v, 0, 4).removeO().expand()
    assert iv.coeff(v, 1) == w / 2
    for i, c in ((2, -x / 2 + w * r14 / 2), (3, -y / 2 + w * (r13 / 2 - 3 * x / 4))):
        assert sp.rem(iv.coeff(v, i) - c, w**2, w) == 0
    # R6 = x R8/2 + Delta6/K, so the R8 part of h11 includes x I1/2.
    assert (
        sp.expand(iv.coeff(v, 3) + x * iv.coeff(v, 1) / 2).coeff(w, 1) == (r13 - x) / 2
    )
    c = [(-1) ** i * sp.binomial(sp.Rational(1, 2), i) for i in range(12)]
    g = c[10] - 3 * c[9] / 4
    h = c[11] - 5 * c[9] / 8
    assert g == -sp.Rational(143, 131072)
    assert h == -sp.Rational(39, 32768)
    assert 3 * (4 * h - 2 * g) ** 2 - 50 * g**2 == -sp.Rational(339859, 8589934592)
    print("Reciprocal square root and the far cut OK.")


if __name__ == "__main__":
    slopes()
    geometry()
    cuts()
