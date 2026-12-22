"""Prove physical factors and all five automatic top slots identically."""

from math import comb

from sympy import Poly, expand, symbols


def run():
    Z, U, tau, rho = symbols("Z U tau rho")
    h, b, j, k, v, a, xi = symbols("h b j k v a xi")
    d = -4 * h / 3
    e = (a - 4 * v) / 3
    w = h * (v - e) + xi / 4
    H = Z**4 + h * Z**3 + U * (v * Z**2 + w * Z)
    L = Z**2 + d * Z + e * U
    T = (
        Z**6
        + (h + d) * Z**5
        + (v + e) * U * Z**4
        + (w + h * e + v * d) * U * Z**3
        + b * Z**3
        + j * U * Z**2
        + k * U * Z
    )
    g = w - h * e - v * d + 2 * d * e

    def free(W):
        W = Poly(W, U)
        W = sum(z * (tau * Z + rho) ** (m // 2) * U ** (m % 2) for (m,), z in W.terms())
        bad = {
            (i, j): z
            for (i, j), z in Poly(W, Z, U).terms()
            if 2 * i + j not in {0, 1, 2, 4}
        }
        assert not bad, bad

    alpha, delta = (h + 1) / 2, (h - 1) / 2
    free(
        (Z**2 + alpha * Z + (alpha * v - w) * U)
        * (Z**2 + delta * Z + (w - delta * v) * U)
        - H
    )
    b0 = b - tau * v * e + d * h**2
    j0 = j - w * d + d * h * v
    numerator = e * b0 + d * j0 - d * h * w - k
    free(
        (
            g * H
            + numerator * Z**2
            + (b0 * g + (h - d) * numerator) * Z
            + (j0 * g + (v - e) * numerator) * U
        )
        * L
        - (d * h * g + numerator) * H
        - g * T
    )

    M, N, R, K, t = symbols("M N R K t")
    pp = (M + N + t * (R + K)) * (M - N + t * (R - K))
    pm = pp.subs(t, -t)
    assert expand(pp + pm - 2 * (M**2 - N**2 + t**2 * (R**2 - K**2))) == 0
    assert expand(pp - pm - 4 * t * (M * R - N * K)) == 0

    # in the five leading drops no product of odd slots can contribute,
    # since both M and R have no drop-one term, and N,K have relative
    # drops at least 4 and 0 respectively.  Contributions of R^2-K^2
    # and N^2 to A start at drop 8, and the terms moved into F,G that
    # start at drop 8 can be omitted. H entries in N,K have no drop one.
    u, r, n, k0, q = symbols("u r n k0 q")
    MM = [1, 0, h + d, v + e, u, w + h * e + v * d]
    RR = [1, 0, h, v, r, w]
    NN = [0, 0, 0, 0, n, 0]
    KK = [k0, 0, h * k0, v * k0, 0, w * k0]

    def conv(V, W):
        return [sum(V[j] * W[m - j] for j in range(m + 1)) for m in range(6)]

    BB = [x - y for x, y in zip(conv(MM, RR), conv(NN, KK))]
    FF = [x + y for x, y in zip(conv(MM, MM), [0, 0, 0, 0, q, 0])]
    top = conv(FF, BB)
    assert all(
        expand(top[i] - want) == 0
        for i, want in {0: 1, 1: 0, 2: 0, 3: a, 5: xi}.items()
    )

    # Re-derive both shifted rows and the remaining odd-row factors.
    c, O, Q = symbols("c O Q")
    for i in range(19):
        value = (
            comb(20, i) * (-c) ** (20 - i)
            + comb(19, i) * (O + 20 * c) * (-c) ** (19 - i)
            + comb(18, i) * (Q + 19 * c * O + 190 * c * c) * (-c) ** (18 - i)
        )
        expected = (
            comb(18, i) * Q * (-c) ** (18 - i)
            - (18 - i) * comb(19, i) * O * (-c) ** (19 - i)
            + comb(20, i) * comb(19 - i, 2) * (-c) ** (20 - i)
        )
        assert expand(value - expected) == 0
    print(
        "PASS: symbolic gates 3,4 modulo E, gates 5/6 splitting, leading five constraints, all shifted odd factors"
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run()
