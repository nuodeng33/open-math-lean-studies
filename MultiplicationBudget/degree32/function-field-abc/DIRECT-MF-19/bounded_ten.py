"""Exact jets and readouts for BOUNDED-TEN.md and TEN-TRANSITION.md."""

import sympy as sp


def jets():
    t, x, y, z, b, g, u6, u5, u3, s12, s10, s9, s7 = sp.symbols(
        "t x y z b g u6 u5 u3 s12 s10 s9 s7"
    )
    a = x - 1 / t
    f = y - b
    G = z - a * f - b / t
    A = x - 2 * a
    C = z - 2 * a * y - 2 * b * x + 6 * a * b
    mu = s12 - a / t
    h6 = s10 - b * f - mu / t
    h5 = s9 - a * G - f * mu
    h3 = s7 - G * mu - a * h5 - b * h6
    u = u6 - t * h6 - g * A
    w = u5 - t * h5 - g * (y - 2 * b)
    l = u3 - t * h3 - g * C
    d = l - (y - 3 * b) * u - (x - 3 * a) * w

    def coef(poly, i):
        return sp.expand(poly).coeff(t, i)

    # P8,P6,P5,P3
    q = 2 * u * w
    rows = [q, A * q + d * u, (y - 2 * b) * q + d * w, C * q + d * l]
    # All expansions use d=N10 scaled to one. d in this local block denotes D*.
    assert all(
        sp.cancel(t**i * p).as_numer_denom()[1] == 1
        for p, i in [(u, 2), (w, 1), (l, 2), (d, 2)]
    )
    assert coef(u, -2) == 1 and coef(l, -2) == y - 2 * b
    assert coef(w, -1) == b and coef(d, -2) == -2 * b
    assert sp.expand(coef(l - (y - 2 * b) * u, -1) - b * (2 * g - x)) == 0
    assert sp.expand(coef(C * u - A * l, -3) + 2 * b) == 0
    print("Uniform degree-ten bounds OK")
    r = sp.Symbol("r")

    def at(p, j):
        return coef(p.subs(b, t * r), j)

    phi = u5 - y * g
    J = phi + x * y - z
    T = 2 * r + J
    assert sp.expand(at(w, 0) - r - J) == 0
    assert sp.expand(at(d, -1) + T + 2 * J) == 0
    assert sp.expand(at(l - y * u, -1) + 2 * r) == 0
    assert sp.expand(at(C * u - A * l, -2) - phi + T) == 0
    assert sp.expand(at(rows[0], -2) - T - J) == 0
    assert sp.expand(at(rows[1], -3) - T) == 0
    assert sp.expand(at(rows[2], -2) - y * (T + J)) == 0
    assert sp.expand(at(rows[3], -3) - y * T) == 0
    assert sp.expand(at(rows[3] - y * rows[1], -2) - (T + J) * phi + 2 * T**2) == 0
    powers = (2, 3, 2, 3)
    assert all(
        sp.cancel(t**j * row.subs(b, t * r)).as_numer_denom()[1] == 1
        for row, j in zip(rows, powers)
    )
    p8, p6, p5, p3 = [at(row, -j) / t**j for row, j in zip(rows, powers)]
    hl = p3 - t * r * p6 - a * p5 + 2 * a * t * r * p8
    d2, d1 = p8 / t - p6, (y - t * r) * p8 - p5
    hp = p3 * p8 - d1 * p6 - d2 * p5 + 2 * d2 * d1
    assert sp.expand(coef(hl, -3) - y * (2 * T + J)) == 0
    assert sp.expand(coef(hp, -5) - y * (T - J) * (T + J)) == 0
    print("Fixed-slope coefficients, two guards and projected readout OK")


def residuals():
    b, y, j, U, C, Z, W, T = sp.symbols("b y J U C Z W T")
    # h=K*s. At b=t*r the limiting equation on the three low readouts
    # is parametrized by h, rescaled free coefficient W, and T=2*r+J.
    h = sp.Symbol("h")
    rows = sp.Matrix(
        [h + (T + j) * W, 2 * h + T * W, (2 * j - 3 * T) * h - 2 * T**2 * W]
    )
    jac = sp.factor(rows.jacobian([h, W, T]).det())
    assert sp.expand(jac - (T + 2 * j) * (2 * T * W + 3 * h + W * j)) == 0
    den = 2 * j * Z + 3 * j * U - C
    sol = {
        T: (j * U - C) / (Z + U),
        h: (C * (Z - U) + 2 * j * U**2) / den,
        W: (2 * Z - U) * (Z + U) / den,
    }
    assert all(sp.cancel(p.subs(sol) - val) == 0 for p, val in zip(rows, (Z, U, C)))
    assert sp.cancel(jac.subs(sol) - den) == 0
    # Q0 shift at s=u^2/M, c=y*u+O(1), t=xi/u.
    M, v = sp.symbols("M v")
    xi = 2 * M * v
    h0 = xi**2 / (v * M)
    e6 = 1 - 2 * xi / (v * M)
    assert sp.expand(h0 + xi * e6 + 2 * M * v) == 0
    assert (
        sp.expand((y - 2 * b) * h0 + xi * (y - 3 * b) * e6 + (2 * y - 10 * b) * M * v)
        == 0
    )
    assert sp.expand(2 * (y - 3 * b) * xi / (M * v) + (y - 4 * b) * e6 - y) == 0
    assert sp.expand(-(2 * y - 10 * b - 2 * (y - 2 * b)) / 2 - 3 * b) == 0
    print("Limiting system, tilted slots and exact implicit pivots OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    jets()
    residuals()
