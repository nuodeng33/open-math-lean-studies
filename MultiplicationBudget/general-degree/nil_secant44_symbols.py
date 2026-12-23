"""Characteristic-zero tests for the real reciprocal chart."""

import sympy as s
from flint import fmpq_mpoly_ctx


def finite():
    # Each named coefficient of the prescribed product is an independent
    # affine function in a finite position u. d denotes y-(a-A).
    names = ("u", "d", "a", "b0", "A", "C", "alpha", "lam", "ell", "j", "m") + tuple(
        f"r{i}" for i in range(18)
    )
    c = fmpq_mpoly_ctx.get(names)
    u, d, a, b0, A, C, alpha, lam, ell, j, m, *r = c.gens()
    f3, f2, m3, m2, m1, n3, n2, n1, target = [
        r[i] + u * r[i + 1] for i in range(0, len(r), 2)
    ]
    h = -c.constant(1) / 3
    P = A * u + C
    B = b0 + a * u - P
    y = a - A + d
    D = u * u - 4 * P
    J = (u * B - y * D) / 2
    K = (B * B - y * y * D) / 4
    phi3, phi2 = f3 - J, f2 - K
    c0 = m3 - h * B - j * u - 2 * P
    c1 = m2 - j * B - J - h * phi3
    c2 = m1 - j * phi3 - phi2
    d0 = n3 - m * u - h * (2 * j + u)
    d1 = n2 - m * B - h * c0 - j * j - j * u - P
    d2 = n1 - j * c0 - c1 - m * phi3
    f = c2 - (B - y * u) * c0 / 2 - y * c1
    q = d2 - (B - y * u) * d0 / 2 - y * d1
    E = u * c0 - 2 * c1
    H = u * d0 - 2 * d1
    g = 1 + 7 * lam / 3
    gt = 1 - lam / 3
    L2 = (
        u * ell
        + 2 * P * g
        + B * gt
        + alpha * (2 * j * m + u * m + d0 * h)
        + 2 * lam * (j * j + u * j + P + c0 * h)
    )
    assert L2.derivative("C") == 1 + 77 * lam / 9
    assert L2.derivative("A") == u * (1 + 77 * lam / 9)
    assert E.derivative("d") == -4 * D / 3 and not H.derivative("d")
    rem = (
        D * (phi3 * ell + phi2 * g - target - (11 * lam - 9) * f / 33)
        + alpha * (D * c0 * d0 - E * H) / 2
        + lam * (D * c0 * c0 - E * E) / 2
    )
    assert f.derivative("d").derivative("d") == -11 * D / 6
    assert f.degrees()[1] == 2 and q.degrees()[1] == rem.degrees()[1] == 1

    def coeff(z, i):
        for _ in range(i):
            z = z.derivative("d")
        return z.subs({"d": 0}) / (2 if i == 2 else 1)

    f0, f1, f2 = [coeff(f, i) for i in range(3)]
    q0, q1 = [coeff(q, i) for i in range(2)]
    R0, R1 = [coeff(rem, i) for i in range(2)]
    assert [v.degrees()[0] for v in (f0, f1, f2, q0, q1, R0, R1)] == [
        1,
        2,
        2,
        1,
        2,
        3,
        4,
    ]
    assert (f0 * q1 * q1 - f1 * q0 * q1 + f2 * q0 * q0).degrees()[0] <= 5
    assert (R0 * q1 - R1 * q0).degrees()[0] <= 5
    print("Finite elimination degrees and affine P pivot verified symbolically")


def arm():
    t, j, m, ell, lam, alpha = s.symbols("t j m ell lam alpha")
    p1, p2, b1, b2, c1, c2, d1, d2 = s.symbols("p1 p2 b1 b2 c1 c2 d1 d2")
    h = -s.Rational(1, 3)
    g = 1 + 7 * lam / 3
    gt = 1 - lam / 3

    def parts(p, b, c, d):
        return (
            t**3 + p * t**2 + b * t,
            h * t**2 + (j + p) * t + c,
            m * t + d,
            gt * t + ell + p * g,
        )

    A1, B1, C1, D1 = parts(p1, b1, c1, d1)
    A2, B2, C2, D2 = parts(p2, b2, c2, d2)
    u, B, P, J = p1 + p2, b1 + b2, p1 * p2, p1 * b2 + p2 * b1
    r1 = s.expand(A1 * B2 + A2 * B1)
    r2 = s.expand(A1 * C2 + A2 * C1 + B1 * B2)
    r3 = s.expand(A1 * D2 + A2 * D1 + alpha * (B1 * C2 + B2 * C1) + 2 * lam * B1 * B2)
    c0 = r1.coeff(t, 3) - h * B - j * u - 2 * P
    cy = r1.coeff(t, 2) - j * B - J
    d0 = r2.coeff(t, 3) - m * u - h * (2 * j + u)
    dy = r2.coeff(t, 2) - m * B - h * c0 - j * j - j * u - P
    for item in (
        c0 - c1 - c2,
        cy - p2 * c1 - p1 * c2,
        d0 - d1 - d2,
        dy - p2 * d1 - p1 * d2,
    ):
        assert not s.expand(item)
    for item in (cy - p1 * c0, dy - p1 * d0):
        assert not s.expand(item.subs(p2, p1))
    want = (
        u * ell
        + 2 * P * g
        + B * gt
        + alpha * (2 * j * m + u * m + d0 * h)
        + 2 * lam * (j * j + u * j + P + c0 * h)
    )
    assert not s.expand(r3.coeff(t, 2) - want)
    D = (p1 - p2) ** 2
    E = u * c0 - 2 * cy
    H = u * d0 - 2 * dy
    assert not s.expand(
        D * r3.coeff(t, 0)
        - alpha * (D * c0 * d0 - E * H) / 2
        - lam * (D * c0 * c0 - E * E) / 2
    )
    print(
        "Raw finite arms, equal leading coefficients and cubic t^2 and constant rows verified"
    )
    # k=0 in the actual U,U^2 basis. Arbitrary low coefficients are allowed.
    n, v, b = s.symbols("n v b")

    def lower(p, d):
        return -n * t**2 / 3 + (v + p * n) * t + d

    low = lower(p1, d1)
    val = s.expand(
        A1 * (t + ell + p2) + A2 * (t + ell + p1) + c1 * lower(p2, d2) + c2 * low
    )
    assert val.coeff(t, 4) == 2 and s.expand(val.coeff(t, 3) - 2 * (ell + u)) == 0
    # Reciprocal zero is also a product, with second arm of pure degree two.
    vzero = s.expand(
        A1 + (t**2 + b * t) * (t + ell + p1) + c1 * (n * t + d2) + c2 * low
    )
    assert vzero.coeff(t, 4) == 0 and vzero.coeff(t, 3) == 2
    print("k=0: both cubic upper rows verified at finite positions and reciprocal zero")


def example():
    t, Y = s.symbols("t Y")
    G = t**5 - 2 * t**4 + 2 * t**3 + t - 1
    F, D = s.div(t**11, G, t)
    assert s.degree(D, t) == 3
    r, ss = D.coeff(t, 3), D.coeff(t, 2)
    cols = [t**i * G for i in range(6)] + [t**i * F for i in range(4)] + [r * t]
    mat = s.Matrix(
        [[f.expand().coeff(t, i) for f in cols] for i in range(1, 11)]
        + [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2]]
    )
    assert mat.det() == -7336

    def solve(rhs, last):
        sol = mat.inv() * s.Matrix(
            [rhs.expand().coeff(t, i) for i in range(1, 11)] + [last]
        )
        return (
            sum(sol[i] * t**i for i in range(6)),
            sum(sol[i + 6] * t**i for i in range(4)),
            sol[-1],
        )

    h = s.Rational(-1, 3)
    F1, G1, j = solve(2 * h * F * t**4 - r * h * t**2 - ss * t, -4 * h)
    G1 -= 2 * h * t**4
    _, G2, m = solve(-F1 * G1, h * h)
    x = -2 - Y
    M = h - 2 * m
    assert M != 0
    J = 3 + 2 * x * Y
    K = 3 * Y + x * Y**2
    L3, L2 = 2 - J, -K
    c0 = G1.coeff(t, 3) - h * Y - j - 2 * x
    c1 = G1.coeff(t, 2) - j * Y - J - h * L3
    c2 = G1.coeff(t, 1) - j * L3 - L2
    d0 = G2.coeff(t, 3) - m - h
    d1 = G2.coeff(t, 2) - Y * m - h * c0 - j - x
    d2 = G2.coeff(t, 1) - j * c0 - c1 - m * L3
    f = c2 - 3 * c0 - Y * c1
    q = d2 - 3 * d0 - Y * d1
    phi = s.Poly(f + 2 * j * q / M, Y)
    check = s.Poly(
        680721670359 * Y**3 + 1359830515616 * Y**2 + 5253507176144 * Y + 10819851230864,
        Y,
    )
    assert s.expand(phi.as_expr() + 11 * check.as_expr() / 2042165011077) == 0
    assert check.discriminant() < 0
    assert check.eval(s.Rational(-53, 26)) < 0 < check.eval(s.Rational(-55, 27))
    print("Real specialization has one simple real root in (-53/26, -55/27)")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    finite()
    arm()
    example()
    print("PASS")
