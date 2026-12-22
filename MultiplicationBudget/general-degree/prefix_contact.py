"""Exact coefficient verification for PREFIX-CONTACT.md. Run with assertions."""

import sympy as sp

X, u, v, w, a, b, c, d, A, B, C, D = sp.symbols("X u v w a b c d A B C D")
z, y, L, t, h, f, g, r, eta = sp.symbols("z y L t h f g r eta")


def row(P, i):
    return sp.expand(P).coeff(X, i)


def ell(P):
    return row(P, 3) - u * row(P, 4) - v * row(P, 5) - w * row(P, 6)


def zero(*polys):
    for p in polys:
        assert sp.expand(p) == 0, p


def check_multiplication():
    # Construct the actual basis, including all three changes of lower entries.
    fourth = X**2 * (X**2 + u * X)
    fifth = X * (fourth + (v + u**2) * X**2) - u * fourth
    sixth = X * (fifth + (w + u * v) * X**2) - v * fourth
    zero(fourth - X**4 - u * X**3, fifth - X**5 - v * X**3, sixth - X**6 - w * X**3)
    F = sixth + a * fifth + b * fourth + c * X**2 + d * X
    for j, G in [
        (12, sixth + A * fifth + B * fourth + C * X**2 + D * X),
        (11, fifth + A * fourth + C * X**2 + D * X),
        (10, fourth + C * X**2 + D * X),
    ]:
        product = sp.expand(F * G)
        zero(ell(F), ell(G), row(product, j) - 1)
        equations = [row(product, i) for i in range(j - 1, 6, -1)] + [ell(product)]
        if j == 12:
            variables = [A, b, B, C, D, d]
            expected = (a - A) * (
                C - c - u * (row(G, 3) - row(F, 3)) - v * (B - b) - w * (A - a)
            )
        elif j == 11:
            variables = [a, b, C, D, d]
            Y10, Y9, Y8 = sp.symbols("Y10 Y9 Y8")
            az = Y10 - A
            bz = Y9 - az * A - row(G, 3)
            cz = sp.expand(
                Y8 - az * row(G, 3) - bz * A - row(F, 3).subs({a: az, b: bz})
            )
            assert cz.coeff(A, 3) == -1
            zero(
                *(
                    row(product, i).subs({a: az, b: bz, C: cz}) - goal
                    for i, goal in [(10, Y10), (9, Y9), (8, Y8)]
                )
            )
            expected = C - u * row(G, 3) - v * A - w
        else:
            variables = [a, b, D, d]
            expected = C - u**2 - v
        det = sp.Matrix(equations).jacobian(variables).det()
        zero(det - expected)
    print("Four actual gates and the last three triangular determinants verified.")


def check_inverse():
    N = X**6 + z * X**5 + y * X**4 + L * X**3 + b * X**2 + c * X
    for s in (10, 11, 12):
        Wj = sp.symbols("W:" + str(s))
        Rj = sp.symbols("R:" + str(s))
        W = X**s + sum(val * X**i for i, val in enumerate(Wj))
        R = sum(val * X**i for i, val in enumerate(Rj))
        Y = W**2 - R
        dv = sp.symbols("d:" + str(13 - s))
        shift = sum(val * X**i for i, val in enumerate(dv))
        M = W + shift / t
        # Reconstruct the full product with a symbolic square-root scale.
        lam = sp.symbols("lam")
        raw = sp.expand(t * ((M - lam * N) * (M + lam * N) - Y)).subs(lam**2, 1 / t)
        found = {}
        for j in range(12, s - 1, -1):
            found[dv[j - s]] = sp.solve(row(raw, j).subs(found), dv[j - s])[0]
        d0 = shift.subs(found)
        zero(
            d0
            - (
                X**2 / 2 + (z - Wj[9] / 2) * X + y + ((z - Wj[9]) ** 2 - Wj[8]) / 2
                if s == 10
                else X / 2 + z - Wj[10] / 2
                if s == 11
                else sp.Rational(1, 2)
            )
        )
        H = t * R + 2 * W * d0 + d0**2 / t
        J = sp.expand(raw.subs(found))
        zero(
            J - H + N**2,
            row(J, 8) - row(H, 8) + 2 * b + y**2 + 2 * z * L,
            row(J, 7) - row(H, 7) + 2 * c + 2 * z * b + 2 * y * L,
        )
        if s == 10:
            m = Wj[9]
            zero(
                row(J, 9).subs(L, u * y + v * z + w)
                + 2 * (z + u - m) * y
                - t * Rj[9]
                - Wj[7]
                - 2 * (z - m / 2) * Wj[8]
                - m * ((z - m) ** 2 - Wj[8])
                + 2 * (v * z + w)
            )
        if s == 11:
            q = Wj[10]
            yy = (Wj[9] + 2 * q * z - q**2 - z**2) / 2
            zero(row(J, 10).subs(y, yy + t * Rj[10] / 2))
            P = 2 * (z + u) * yy + 2 * (v * z + w) - Wj[8] - (2 * z - q) * Wj[9]
            zero(
                row(J, 9).subs(L, u * y + v * z + w).subs(y, yy + t * Rj[10] / 2)
                - t * (Rj[9] - (z + u) * Rj[10])
                + P
            )
    print(
        "Recovered shifts at 20, 22, 24 from complete products. Rows 7 through 12 verified."
    )


def check_degree_20():
    # Weighted leading forms at both infinite ends and the finite pole.
    e = sp.symbols("e")
    # z -> infinity, y/z -> h/2, L/z -> u*h/2+v
    yi = h / 2
    Li = u * yi + v
    bi = sp.expand((f - yi**2 - 2 * Li) / 2)
    ci = -bi
    zero(2 * bi - (f - h**2 / 4 - u * h - 2 * v), -2 * bi * ci - 2 * bi**2)
    # y -> infinity, z -> h-u
    bp = -sp.S.Half
    cp = -(h - u) * bp - u
    np = (
        X**6
        + (h - u) * X**5
        + e * X**4
        + u * e * X**3
        + bp * e**2 * X**2
        + cp * e**2 * X
    )
    zero(sp.expand(-ell(np**2)).coeff(e, 4) - h / 2 + 5 * u / 4)
    print("Degree 20 has opposite signs at infinity and equal generic pole signs.")


def check_degree_22():
    # Derive both target tests directly, without the reduced cubic.
    W = X**11 + X**9 + X**2
    Y = W**2 + X**10 + X**9 - X**3
    yy = (1 - z**2 - t) / 2
    n = X**6 + z * X**5 + yy * X**4 - yy**2 * X**2 / 2 + z * yy**2 * X / 2
    J = t * ((W + (X / 2 + z) / t) ** 2 - Y) - n**2
    zero(
        *(row(J, j) for j in (7, 8, 10, 11, 12)),
        row(J, 9) - t * (z - 1) - z**3 - z,
        row(J, 3) - t - 1 - z * yy**4 / 2,
    )
    Jhit = J - 4 * t * X**3
    vals = []
    for zz in (sp.Rational(1, 8), sp.Rational(1, 4)):
        tt = (zz**3 + zz) / (1 - zz)
        assert tt > 0
        vals.append(row(Jhit, 3).subs({z: zz, t: tt}))
    assert vals[0] > 0 > vals[1]
    print("Degree 22 open-image sign brackets:", *vals)
    # An independent order of limits for the second direction of an affine line.
    nlead = (
        A * t * X**4
        + A * (eta - z) * t * X**3
        - A**2 * t**2 * X**2 / 2
        + A**2 * t**2 * (3 * z / 2 - eta) * X
    )
    Jlead = sp.expand(-(nlead**2))

    def p(P):
        return row(P, 5) + h * row(P, 6)

    def e(P):
        return ell(P).subs(v, 0)

    K = sp.expand((z + h) * e(Jlead) - p(Jlead) * e(nlead))
    limit = sp.expand(K.coeff(t, 4) / A**4)
    zero(
        limit
        - (z + h) * (3 * z / 2 - eta + u / 4)
        - (eta - z - u) * (4 * z - 3 * eta - h),
        limit.coeff(z, 2) + sp.Rational(5, 2),
    )
    print("Fixed-z limit at positive infinite t verified.")


def check_lines():
    p = sp.symbols("p")
    series = sp.series(sp.sqrt(1 + 2 * z * p), p, 0, 6).removeO()
    n = sp.expand(X**6 * series.subs(p, 1 / X))
    H = X**12 + 2 * z * X**11
    J = sp.expand(H - n**2)
    zero(*(row(J, j) for j in range(7, 13)))
    leading = []
    for j in (4, 5, 6):
        K = sp.Poly(row(n, j) * ell(J) - row(J, j) * ell(n), z)
        leading.append(K.LC())
        assert K.degree() == 15 - j
    assert leading == [sp.Rational(11, 128), sp.Rational(11, 32), sp.Rational(77, 32)]
    print("Line determinants at 22 and 24:", *leading)


if __name__ == "__main__":
    assert __debug__
    check_multiplication()
    check_inverse()
    check_degree_20()
    check_degree_22()
    check_lines()
