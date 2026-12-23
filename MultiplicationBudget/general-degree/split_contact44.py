"""Algebraic checks for the split boundary of the two-quartic chart."""

import sympy as sp

from double_four44 import zero


def split():
    t, c, d, f, W = sp.symbols("t c d f W")
    s = 1 - 2 * t
    delta = s * s - 4 * t
    omega = sp.symbols("omega")
    v = (3 * c - 2 * d) / 4
    j = -d / 3
    kappa = c - 2 * d / 3
    m = c * kappa / 2 + s * (c * c / 2 - v * c) - j * (d - t * c)
    M = 4 * omega**2 + 2 * omega + 3 + (6 - 16 * omega) * t
    zero(12 * m.subs(d, c * omega) - c * c * M)
    chi = d - t * c - s * s * c / 2
    zero(chi + (delta * c) / 2 - (d - 3 * t * c))
    assert sp.discriminant(M.subs(t, sp.Rational(1, 2)), omega) < 0
    for sign in (1, -1):
        root = 1 + sign * sp.sqrt(3) / 2
        theta = 6 - sign * 5 * sp.sqrt(3) / 2
        zero(delta.subs(t, root))
        zero(M.subs({t: theta, omega: 3 * root}))
        zero(delta.subs(t, theta) - (172 - sign * 100 * sp.sqrt(3)))
        assert (delta.subs(t, theta) > 0) == (sign == -1)
        assert theta != root
    L = f + c * W
    p = L**2 / 2
    assert sp.degree(L**3, W) == 3
    a = sp.Symbol("a")
    step = a + kappa * W
    N = L * step
    G = L**2
    zero(sp.expand(N).coeff(W, 2) - c * kappa)
    zero(sp.expand(G).coeff(W, 2) - c * c)
    zero(2 * p * L - L * G)
    zero(2 * p * N - L**3 * step)
    print(
        "Nonzero active coordinate: first odd coefficients and two prescribed split positions"
    )


def coordinates():
    U, W, Z, A, B, C, c, f, t = sp.symbols("U W Z A B C c f t")
    Q = W**2 - A * W - C - t * Z
    rule = Q**2 - B**2 * W
    R = sp.rem((f + c * W) ** 4 / 4, rule, W)
    zero(sp.expand(R).coeff(W, 3) - (f * c**3 + A * c**4 / 2))
    zero(sp.diff(R, t).subs(t, 0) - c**4 * Z * (W**2 - A * W - C) / 2)
    zero(sp.diff((W**3 - A * W**2 - C * W - t * Z * W) / B, t) + Z * W / B)
    zero(
        sp.rem((W**3 - A * W**2 - C * W - t * Z * W) / B - U**3, W - U**2, W).subs(
            C, U**4 - A * U**2 - B * U - t * Z
        )
    )
    print("W = U^2 coordinate, cubic readout and first table correction")


def flat():
    x, y, a, b, u, v = sp.symbols("x y a b u v")
    z = -2 * x * y
    tm = 1 - sp.sqrt(3) / 2
    tp = 1 + sp.sqrt(3) / 2
    am = 1 / (sp.Rational(1, 2) - tm)
    ap = 1 / (sp.Rational(1, 2) - tp)
    zero(sp.radsimp(am - (1 + sp.sqrt(3))))
    zero(sp.radsimp(ap - (1 - sp.sqrt(3))))
    cubic = x * b * y + y * a * x
    zero(sp.radsimp(cubic.subs({a: am, b: ap}) + z))
    for w in (am, ap):
        zero(cubic.subs({a: w, b: w}) + w * z)
    M = sp.Symbol("M")
    zero((-M * u / 2) * (-M * v / 2) - 2 * (-M * M / 4) * (-u * v / 2))
    print("Zero active pair: three possible normalized cubic coefficients")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    split()
    coordinates()
    flat()
