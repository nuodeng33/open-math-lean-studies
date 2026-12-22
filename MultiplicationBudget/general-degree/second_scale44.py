"""Formal residue checks in SECOND-SCALE-44. Run with Python and SymPy."""

import sympy as s

x, I, J, u, v, D, E, K, U, V, M, r, h, f, Y, A, B = s.symbols(
    "x I J u v D E K U V M r h f Y A B"
)
z = 1 / x
omega = I * u + J * v
Z = z + omega / 2


def mixed(F):
    return s.factor(s.diff(F, I, J).subs({I: 0, J: 0}))


def low(F, axis):
    return s.factor(s.diff(F, axis).subs({I: 0, J: 0}))


def coef(F, n):
    return s.factor(s.series(F, x, 0, n + 1).removeO().expand().coeff(x, n))


def verify_twelve():
    H = z * z + omega * z + u * v * I * J / 2
    assert mixed(H - Z**2) == 0
    fres = z**2 + D * z + E + omega * z / 2 + D * omega / 2 + r * I * J
    gres = Z + K
    W = H * z + (D + K) * H + (E + D * K) * z + U * I + V * J + M
    delta = fres * gres - W
    assert coef(low(delta, I), -1) == -K * u / 2
    assert coef(low(delta, J), -1) == -K * v / 2
    assert coef(mixed(delta), -1) == r
    delta = delta.subs({K: 0, r: 0, U: E * u / 2, V: E * v / 2, M: 0})
    assert low(delta, I) == low(delta, J) == mixed(delta) == 0
    assert not s.expand(delta.subs({I: 0, J: 0}))
    G = Z**2 * z * (1 + D / z + E / (z * Z)) ** (-s.Rational(1, 2))
    assert coef(mixed(G), 1) == 3 * u * v * D**2 / 16
    print("Twelve first. The normalized residue is 3*u*v*D^2/16.")


def verify_eight():
    H = z * z + omega * z + h * I * J
    S = H + D * (z + U * I + V * J) + M
    F = z * H * (S / H) ** (-s.Rational(1, 3))
    for axis, aa, bb in [(I, u, U), (J, v, V)]:
        assert s.expand(coef(low(H * z / S, axis), 1) - D * (aa - bb)) == 0
        assert coef(low((H * z / S) ** 3 / F, axis), 1) == -aa
        pair = low(F - z * H + D * H / 3, axis)
        assert s.expand(coef(pair, -1) - D * (aa - bb) / 3) == 0
        assert coef(low(F.subs({U: u, V: v, h: 0}), axis), 1) == -14 * D**3 * aa / 81
    print("Eight first. The last mixed pair is -14*D^3*(u,v)/81.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    verify_twelve()
    verify_eight()
