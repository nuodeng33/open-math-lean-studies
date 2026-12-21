"""Exact Laurent check of the x->infinity limit in SEVEN-UPPER.md.
No evaluation at large real x. Two ring generators stand for x and 1/x.
"""

from collections import defaultdict
from fractions import Fraction as Q

from sympy.polys.domains import QQ
from sympy.polys.rings import ring

from seven_upper import res
from seven_upper import x as X

R, t, u = ring("t,u", QQ)


def laurent(f):
    out = defaultdict(int)
    for (a, b), c in R(f).items():
        out[a - b] += c
    return {k: v for k, v in out.items() if v}


def check(w, h, y, c, delta, factor):
    assert c and h and delta != h * w
    l2 = 3
    l1 = 2
    L = X**4 + l2 * X**2 + X * l1
    H = (
        X**8
        + factor * l2 * X**6
        + X**5 * (2 * l1 + u * delta)
        + X**3 * (h + l2 * (factor * l1 + u * delta))
    )
    assert laurent(res(H / L) - h) == {}
    T = H * L
    Y = T**3 * H + sum((i**2 - 7) * X**i for i in range(39)) + 17 * X**40
    A = res(Y / (T**3)) * Q(1, h)
    W = (Y / (T**3) - H - (H / L) * A).pos()
    D = (H / L).pos()
    targetW = D * w - X**2 * t - X * (u * h * y)
    H += (W - targetW) / 4
    T = H * L
    W = targetW
    B = H + W
    sig = delta - h * w + (factor - 2) * l2 * u * h * y
    assert not laurent(res(W * L**2 / H) - sig)

    alpha = h * y * u**2
    beta = c * u**2
    g = (A - c) * Q(1, 3)
    m = -alpha * Q(6, h) + w * beta
    e0 = m * Q(-2, c)
    z = -2 * m * u
    d = (
        -res(Y / (B * (T + g * H) * H)) * Q(1, delta - h * w)
        if factor == 2
        else t * t * 4 + u * 5 + 1
    )
    G0 = B * (T + H * g) + T * d
    q = Y / (G0**2)
    V0 = X**2 + X * alpha
    P0 = D * (-alpha * Q(6, h)) + W * beta
    a = B * q
    p = B * B * Y / G0**3
    b = B * Y / G0**3
    ll = B**3 * Y / G0**4

    def d3(F):
        return F[-3] - alpha * F[-2]

    def d7(F):
        return F[-7] - alpha * F[-6] + (l1 - alpha * l2) * F[-4]

    parts = [
        d7(p * V0 * (2 * e0)),
        d7(b * V0 * P0 * 2),
        d7(-q * z - ll * V0**3),
        2 * u * e0 * d3(a),
        2 * u * d3(q * P0),
        -2 * u * d3(p * V0**2),
    ]
    Ebar = Q(12 * y, c) - 2 * w
    expect = [0, 2 * c, 0, Q(-3, 4) * Ebar, 2 * c, 2 * c]
    for actual, ex in zip(parts, expect):
        coeffs = laurent(t * actual)
        assert max(coeffs, default=0) <= 0
        assert coeffs.get(0, 0) == QQ((l1 * ex).numerator, (l1 * ex).denominator), (
            coeffs,
            ex,
        )
    print("pass", factor, w, h, y, c, delta, "leading", l1 * sum(expect))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for tup in [(3, 5, 4, 7, 4), (-3, 5, 6, -7, 2), (2, 3, 3, 1, 4)]:
        for factor in (2, 5):
            check(*tup, factor)
    print("PASS")
