"""Exact low-line tests and an independent rational check of the cubic slopes."""

from math import gcd

from flint import fmpq as Q
from flint import fmpq_mat as Mat
from flint import fmpq_poly as Poly

from c_reflect_fold import SEED

x = Poly([0, 1])


def chart(c, j):
    A, B, C, h, U, V, K = c[:7]
    a, b, m, t = c[17:21]
    if j == 4:
        h = A * B / 2 + t * h
    D = x**8 + A * x**6 + B * x**5 + C * x**4 + h * x**3 + U * x**2 + V * x + K
    M = x**12 + (h + A * c[8] + B * c[7] - 2 * A * B) * x**7
    for k, v in zip([10, 9, 8, 6, 5, 4, 3, 2, 1, 0], c[7:17]):
        M += v * x**k
    if j == 4:
        z = x**4 + (A * x**2 + B * x) / 2
        W = a * D + b * x**2 + m * x
        add = c[3] * x**3
    else:
        z = x**j
        W = a * D + b * x**4 + m * x ** (3 - j)
        add = 0 * x
    out = (
        D
        * (
            M**2
            - 2 * z * W
            - t * W**2
            + add
            + c[21] * D
            + c[22] * x**4
            + c[23] * x**2
            + c[24] * x
            + c[25]
        )
        + c[26] * M
    )
    return [out[k] for k in [3, *range(5, 31)]]


def interpolation(n):
    return Mat([[i**j for j in range(n)] for i in range(n)]).inv()


diff = interpolation(10)


def variation(c, j, d, k):
    B = Mat([chart([a + i * b for a, b in zip(c, d)], j) for i in range(10)])
    return (diff * B).tolist()[k]


def jac(c, j):
    return Mat(
        [variation(c, j, [int(k == i) for i in range(27)], 1) for k in range(27)]
    ).transpose()


def apply(c, delta, s):
    return [a + s * b for a, b in zip(c, delta)]


def verify(j, low):
    c = list(map(Q, SEED))
    delta = [0] * 22 + ([-1, 1, -5, -1, 1] if low else [0, 0, 1, 0, 0])
    if not low:
        c[24] = 0
    M = jac(c, j)
    N = jac(apply(c, delta, 1), j) - M
    # Full rational calculation. Reduced to mod Delta after interpolation.
    m = 10 if low else 13
    data = []
    for s in range(m + 1):
        J = M + N * s
        d = J.det()
        assert d
        C = J.inv() * d
        v = [C[i, 0] for i in range(27)]
        h = variation(apply(c, delta, s), j, v, 2)
        T = sum(C[20, i] * h[i] for i in range(27))
        data.append([d, v[20], T])
    D, U, T = [
        Poly(line) for line in (interpolation(m + 1) * Mat(data)).transpose().tolist()
    ]
    assert D.gcd(U * T * D.derivative()).degree() == 0
    assert D.degree() == (2 if low else 3)
    coeffs = [int(v) for v in D.coeffs()]
    a = gcd(*coeffs)
    assert D == Poly(coeffs)
    if low:
        assert coeffs[1] ** 2 > 4 * coeffs[0] * coeffs[2]
    print(
        "remainder" if low else "DX",
        j,
        "content",
        a,
        "primitive",
        [v // a for v in coeffs],
        "rational gcd 1",
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for mode in (True, False):
        for j in (1, 2, 4):
            verify(j, mode)
