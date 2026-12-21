"""Standard-library check of the quartic branches through actual split inputs."""

import json
from math import isqrt
from pathlib import Path

from dyadic_chart import J0, J1, UNIT, Poly, linear, refine, verify

if not __debug__:
    raise RuntimeError("enable assertions")


def monomial(i):
    return Poly([J0] * i + [J1])


def program(z):
    I, X, S, C, Q0, Z5, Z6, Z7 = [monomial(i) for i in range(8)]
    t, a, b, c, d, w, l, n2, n1, r, h2, h1 = z[:12]
    Q = Q0 + C * t
    A = Z6 + Z5 * a + C * b
    T = Z7 + Z5 * c + C * d
    V = [T, A, Q, S, X]
    u = T + Q * r + S * h2 + X * h1
    v = A * w + Q * l + S * n2 + X * n1
    H = u * u - v * v + linear(z[12:17], V)
    N = linear(z[17:22], V)
    R = T + linear(z[22:26], V[1:])
    L = linear(z[26:31], V)
    s, e, q = z[31:34]
    D = H - R * e / 2

    def real_pair(spacing):
        m = D + R * spacing
        n = N + L * spacing
        return (m + n) * (m - n)

    P = (real_pair(s) + real_pair(-s)) / 2
    # This old-space combination is (pair(s)-pair(-s))/(4s).
    B = D * R - N * L
    W = [H, *V, I]
    M = P + B * e + linear(z[41:48], W)
    J = B * q + linear(z[34:41], W)
    Y = M * M - J * J + linear(z[48:55], W)
    assert len(Y.c) == 57 and not Y[55].d and not Y[55].v.bound()
    return Poly(Y.c[:55] + [Y[56]])


def main():
    seeds = json.loads(
        Path(__file__).with_name("quartic55.json").read_text(encoding="utf-8-sig")
    )
    for key, sign in [("positive", 1), ("negative", -1)]:
        a = seeds[key]
        assert len(a) == 55 and all(type(t) is int for t in a)
        z = [t * (UNIT >> 46) for t in a]
        z[31] = isqrt(z[31] * UNIT)
        target = monomial(4)
        if sign < 0:
            target = -target

        def chart(x, goal=target):
            return program(x) - goal

        center = refine(chart, z, 4)
        assert center[31] - (UNIT >> 40) > UNIT // 4
        assert center[0] * sign - (UNIT >> 40) > UNIT // 5
        assert center[0] * sign + (UNIT >> 40) < UNIT
        print(key, "real spacing > 1/4, signed slope in (1/5,1)")
        verify(chart, center, 40, 16, 145, 2)
    print("PASS")


if __name__ == "__main__":
    main()
