"""Check the Fourier support of the affine third-space invariant.
Pure integer intervals. See PREFIX-ORBIT.md.
"""

import eight_cubic
import seven_cubic
import six_cubic
from dyadic_chart import UNIT, Box, coefficient_boxes, dot, propose_inverse, refine


def check(model):
    z = refine(model.chart, [x * UNIT // 10**17 for x in model.SEED], 3)
    n = len(z)
    r = n + 1
    p = r - 3
    if p not in (29, 41, 53) or any(p % i == 0 for i in range(2, p)):
        raise ArithmeticError("unexpected exponent")
    R = UNIT >> 78
    f, J0 = coefficient_boxes(model.chart, z, 0)
    A = propose_inverse(J0)
    _, J = coefficient_boxes(model.chart, z, R)
    if r > 32 and z[23] <= R:
        raise ArithmeticError("spacing")
    if any(abs(z[i]) <= R for i in (2, 3)):
        raise ArithmeticError("invariant domain")
    for i, row in enumerate(A):
        if sum(map(abs, row)) >= UNIT << 10:
            raise ArithmeticError("norm")
        a, b = dot(row, f)
        if (abs(a) + b) << 150 >= UNIT**2:
            raise ArithmeticError("correction")
        loss = 0
        for j, col in enumerate(zip(*J, strict=True)):
            a, b = dot(row, col)
            loss += abs(a - int(i == j) * UNIT**2) + b
        if loss << 32 >= UNIT**2:
            raise ArithmeticError("defect")
    # Every entry of the inverse differs from A/UNIT by at most 2^-21.
    u, v = Box(z[2], R), Box(z[3], R)
    for i in range(5, n):
        du, dv = Box(A[2][i], UNIT >> 21), Box(A[3][i], UNIT >> 21)
        direction = Box(2 * UNIT) * u * dv - Box(3 * UNIT) * v * du
        if abs(direction.c) - direction.r <= UNIT >> 8:
            raise ArithmeticError(("insufficient support", r, i))
    print("degree", r, "orbit", p, "nonzero weights 2 to", r - 5, "rank", r - 6)
    print("defect < 2^-32, every tested |2 H6 dH5 - 3 H5 dH6| > 2^-8")


if __name__ == "__main__":
    for name in (six_cubic, seven_cubic, eight_cubic):
        check(name)
    print("PASS")
