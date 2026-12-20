"""Exact radial ordering checks. Execute python -B radial_six.py."""

import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import sympy as sp
from flint import fmpq as Q
from replay_constant import HERE, PIN

if not __debug__:
    raise RuntimeError("Enable assertions.")


def upstream():
    names = (
        "shift_high",
        "joint_certificate",
        "uniform_axis",
        "real_finite_flag",
        "finite_flag",
        "shift_zero",
        "zero_pencil",
        "polar_axis",
        "linear_head",
        "linear_endpoint",
        "vertical_degree",
        "ray_index",
        "reciprocal_g",
        "g_small",
        "index_zero",
    )
    files = [
        "a_exchange/boundary_chart/model.py",
        "a_exchange/boundary_chart/polynomial.py",
    ]
    files += ["synthesis/a_" + j + ".py" for j in names]
    with TemporaryDirectory(prefix="mf25-six-") as temp:
        root = Path(temp)
        for name in files:
            dest = root / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(
                subprocess.check_output(
                    [
                        "git",
                        "cat-file",
                        "blob",
                        f"{PIN}:MultiplicationBudget/degree32/{name}",
                    ],
                    cwd=HERE,
                )
            )
        sys.path.insert(0, str(root / "synthesis"))
        try:
            import a_index_zero as idx

            assert Path(idx.__file__).parent == root / "synthesis"
            return idx
        finally:
            sys.path.pop(0)


def center():
    return {
        i + 10: Q(v, 1024)
        for i, v in enumerate(
            (
                -2764,
                -549520,
                60899,
                -70841,
                -2161,
                118848,
                -12767,
                8576,
                768,
                -16937,
                1024,
                0,
            )
        )
    }


def coordinates(idx):
    u = idx.x
    H = sp.Symbol("H")
    s = idx.names[7:22]
    Y = s[13]
    f, g = (sp.expand(64 * idx.F), sp.expand(256 * idx.G))
    y, z = (idx.names[j] / idx.names[34] for j in (33, 32))
    a4 = 128 * H * z - 157 * H * s[14] + 72 * s[12] * Y - 9 * Y * s[14] ** 2 - 96 * s[9]
    a2 = (
        -128 * H**2 * y
        + 96 * H * s[10]
        - 72 * H * s[12] * s[14]
        - 36 * H * Y**2
        + 21 * H * s[14] ** 3
    )
    assert not sp.expand(
        f - 25 * Y * u**6 + 120 * H * u**5 - a4 * u**4 - a2 * u**2 - 100 * H**3
    )
    D = -75 * H * s[14] + 120 * s[12] * Y - 15 * Y * s[14] ** 2 - 160 * s[9]
    c = H * (-160 * s[10] + 120 * s[12] * s[14] + 60 * Y**2 - 35 * s[14] ** 3)
    T = sp.expand((g - s[14] * u * f) / u**5 + 2 * f / u**3)
    L = T.coeff(u, 0)
    assert not sp.expand(
        T
        - L
        - 55 * Y * u**3
        + 200 * H * u**2
        - D * u
        - (6 * a2 + c) / u
        - 380 * H**3 / u**3
    )
    sub = {idx.names[j]: sp.Rational(str(v)) for j, v in center().items()}
    assert (s[13] * s[14] - 4 * s[11] / 3).subs(sub) == -1
    sub[H] = -1
    assert Y.subs(sub) == 1 and D.subs(sub) == sp.Rational(1285, 128)
    assert c.subs(sub) == 1280
    assert not sp.expand(a4.subs(sub) + 128 * z - sp.Rational(771, 128))
    assert not sp.expand(a2.subs(sub) + 128 * y + 768)
    print("Sextic, both orientation factors, and the twelve leading labels checked.")


def radial():
    a, b, e, d, D, c, A, C = sp.symbols("a b e d D c A C", real=True)

    def ft(v, sign):
        f = 25 * v**2 + 120 * sign * d * v - A + C / v**2 - 100 / v**4
        T = 55 * v**3 + 200 * sign * d * v**2 + D * v + (6 * C + c) / v - 380 / v**3
        return f, T

    f, t = ft(a, e)
    g, w = ft(b, e)
    q, p, r = a * b, a + b, a / b
    val = 25 * q**2 + 120 * e * d * q**2 / p + 100 * (a**-2 + b**-2)
    assert not sp.cancel((f - g).subs(C, val))
    threshold = 25 * b**4 + 60 * e * d * b**3 + 200 / b**2
    assert not sp.cancel(g.diff(b) + 2 * (C - threshold) / b**3)
    rhs = 4 / q**2 - b**2 - sp.Rational(12, 5) * e * d * b * (1 + 2 * r) / (1 + r) ** 2
    assert not sp.cancel(val - threshold - 25 * (1 - r**2) * b**2 * rhs)
    slope = (
        (1 - 4 / q**3) * (55 * p**2 - 205 * q)
        + e * d * (200 * p - 720 * q / p)
        + D
        - c / q
    )
    assert not sp.cancel(((w - t) / (b - a)).subs(C, val) - slope)
    assert 20 * 17 * 4 > 35**2 and 4 * 33 * 11 > 38**2
    assert 3 * (3 - Q(12, 5) * Q(51, 50)) > Q(8, 5) and Q(8, 5) ** 3 > 4
    assert 800 * Q(51, 50) + 24 < 1215 and 30 * Q(49, 50) > 12
    print("Same-ray divided difference and middle-root inequality checked.")


def outer():
    p, m, d, D, c, R, U = sp.symbols("p m d D c R Q", real=True)
    A = 25 * (R**2 + 2 * U) - 120 * d * (R + U / R) + 100 / U**2
    C = 25 * U**2 - 120 * d * U**2 / R + 100 * (R**2 + 2 * U) / U**2
    V = (1 + 4 / U**3) * (55 * R**2 + 205 * U) - d * (200 * R + 720 * U / R) + D + c / U
    V2 = -95 * (R**2 + U) + 520 * d * R + D + 6 * A + c / U + 220 * (R**2 + U) / U**3
    V3 = (55 - 380 / U**3) * (R**2 + U) - 200 * d * R + D + (6 * C + c) / U
    assert not sp.cancel(V - V2) and not sp.cancel(V - V3)

    def T(v, e):
        assert not sp.cancel(
            (25 * v**2 + 120 * e * d * v - A + C / v**2 - 100 / v**4).subs(
                {R: m - p, U: m * p}
            )
        )
        return 55 * v**3 + 200 * e * d * v**2 + D * v + (6 * C + c) / v - 380 / v**3

    assert not sp.cancel(
        ((T(p, 1) + T(m, -1)) / (m + p) - V).subs({R: m - p, U: m * p})
    )
    r, s = sp.Rational(33, 10), sp.Rational(17, 2)
    at = {R: r, U: s, d: 1, D: sp.Rational(1285, 128), c: 1280}
    assert 55 * 4 > 200 and 205 * 4 > 720
    assert 520 > 4 * 95 and 1280 - sp.Rational(61, 10) * 18 - 285 * 3 > 0
    # Minimum of 50R+360/R^2 is at R^3=72/5.
    assert 75**3 * 72 > 120**3 * 5
    for u in (3, s):
        assert A.subs(at | {U: u}) < -sp.Rational(61, 10)
    assert 25 * r < 120 and C.subs(at) < -769
    assert 110 * r > 200 and 205 * r < 720
    assert V.subs(at) > 2
    assert (55 - 380 / s**3) * 2 * r > 200 and 6 * (-769) + 1280 < 0
    assert (V3 - 6 * (C + 769) / U).subs(at) > 12
    print("Opposite rays, endpoint substitutions, and strict margins checked.")


if __name__ == "__main__":
    coordinates(upstream())
    radial()
    outer()
