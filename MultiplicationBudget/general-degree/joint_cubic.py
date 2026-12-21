"""Joint checks of the degree 32, 44 and 56 charts in CUBIC-LINE.md.

Standard-library arithmetic on closed dyadic boxes. The source maps use
only real arithmetic and the positive square root of the spacing.
"""

from math import isqrt

import eight_cubic
import seven_cubic
import six_cubic
from dyadic_chart import ONE, UNIT, Box, Jet, dot, propose_inverse, refine, verify

CHARTS = [six_cubic, seven_cubic, eight_cubic]


def interval(lo, hi):
    if lo > hi:
        raise ArithmeticError("empty interval")
    mid = (lo + hi) // 2
    return Box(mid, hi - mid)


def sqrt_box(z):
    if z.c <= z.r:
        raise ArithmeticError("square root domain")
    return interval(isqrt((z.c - z.r) * UNIT), isqrt((z.c + z.r) * UNIT) + 1)


def reciprocal(z):
    if z.c <= z.r:
        raise ArithmeticError("positive reciprocal required")
    return interval(UNIT**2 // (z.c + z.r), 1 + UNIT**2 // (z.c - z.r))


def lower_eight(z):
    b = z[29]
    g = z[41]
    f = z[40] - b * g
    w = [z[35 + i] - z[30 + i] * f - z[24 + i] * g for i in range(5)]
    return (
        z[:24]
        + [b]
        + z[24:29][::-1]
        + [f]
        + z[30:35][::-1]
        + [g]
        + w[::-1]
        + [z[50] - f * g]
    )


def raise_seven(z):
    b, f, g = z[24], z[30], z[36]
    u, v, w = z[25:30][::-1], z[31:36][::-1], z[37:42][::-1]
    old = [w[i] + f * v[i] + g * u[i] for i in range(5)]
    return (
        z[:24]
        + u
        + [b]
        + v
        + old
        + [f + b * g, g]
        + [Box(0)] * 8
        + [z[42] + f * g]
        + [Box(0)] * 4
    )


def lower_seven(z):
    t = sqrt_box(z[23])
    R = [ONE] + z[12:15]
    M = [z[8 + i] + t * R[i] for i in range(4)]
    N = [z[15 + i] + t * z[19 + i] for i in range(4)]
    inv3 = reciprocal(z[23] * t)
    return (
        z[:8]
        + M
        + z[12:15]
        + N
        + [z[30] * reciprocal(z[23] * z[23])]
        + z[25:30]
        + [b * inv3 for b in z[37:43]]
    )


def raise_six(z):
    R = [ONE] + z[12:15]
    M = [z[8 + i] - R[i] for i in range(4)]
    return (
        z[:8]
        + M
        + z[12:19]
        + [Box(0)] * 4
        + [ONE, Box(0)]
        + z[20:25]
        + [z[19]]
        + [Box(0)] * 6
        + z[25:31]
    )


def invertible(model, box):
    d = len(box)
    x = [Jet(v, {i: ONE}) for i, v in enumerate(box)]
    residual = model.chart(x)
    if len(residual.c) != d + 1:
        raise ValueError("coordinate count")
    J = [[residual[i].d.get(j, Box(0)) for j in range(d)] for i in range(d)]
    B = propose_inverse(J)
    top = 0
    for i, row in enumerate(B):
        s = 0
        for j, col in enumerate(zip(*J, strict=True)):
            c, r = dot(row, col)
            s += abs(c - UNIT**2 * int(i == j)) + r
        top = max(top, s)
    if top << 24 >= UNIT**2:
        raise ArithmeticError("inverse defect")
    print("rank", d, "inverse defect < 2^-24")


def certify(i):
    model = CHARTS[i]
    center = refine(model.chart, [v * UNIT // 10**17 for v in model.SEED], 3)
    print("anchor", len(center) + 1)
    verify(model.chart, center, 78, 10, 150, 2)
    z = [Box(u, UNIT >> 78) for u in center]
    if i == 0:
        a = z
        b = raise_six(a)
        c = raise_seven(b)
    elif i == 1:
        b = z
        a = lower_seven(b)
        c = raise_seven(b)
    else:
        c = z
        b = lower_eight(c)
        a = lower_seven(b)
    if min(u[23].c - u[23].r for u in (b, c)) <= 0:
        raise ArithmeticError("spacing")
    for source in (a, b, c):
        if len(source) in (43, 55):
            flag = source[15] * source[15] - source[23] * source[19] * source[19]
            if abs(flag.c) <= flag.r:
                raise ArithmeticError("factor coincidences")
    for target, box in zip(CHARTS, (a, b, c), strict=True):
        invertible(target, box)


if __name__ == "__main__":
    for i in range(3):
        certify(i)
    print("PASS")
