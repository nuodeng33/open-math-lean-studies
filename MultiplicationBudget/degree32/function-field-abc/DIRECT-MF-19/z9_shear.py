"""Exact identities, limit data and examples for Z9-SHEAR.md. Run with -B."""

from itertools import pairwise, product
from math import prod

import sympy as sp
from flint import fmpq as Q
from flint import fmpq_poly as P

if not __debug__:
    raise RuntimeError("Enable assertions.")

w = P([0, 1])
lc = -Q(715, 65536)


def root(s, r):
    h = [P([1])]
    for j in range(1, 12):
        h.append((s[j] - w * r[j - 1] - sum(h[i] * h[j - i] for i in range(1, j))) / 2)
    return h


def shift():
    x, y, z, a, b = sp.symbols("w y z A B")
    v = sp.Symbol("v")
    # First four coefficients of 1/sqrt(1-wv+(A-wy)v^2+(B-wz)v^3+...).
    u = -x * v + (a - x * y) * v**2 + (b - x * z) * v**3
    inv = sum(sp.binomial(-sp.S.Half, k) * u**k for k in range(4))
    delta = sp.expand((1 - x * v / 2 + a * v**2 / 2 + b * v**3 / 2) * inv / 2)
    assert delta.coeff(v, 0) == sp.S.Half and not delta.coeff(v, 1)
    h10, h11 = (delta.coeff(v, j) for j in (2, 3))
    assert not sp.cancel(2 * h10 / x - (x + 4 * y) / 8)
    assert not sp.cancel(2 * h11 / x - h10 - (x * x + 4 * x * y + 8 * z - 4 * a) / 16)
    # Nonzero triangular coefficient for each of the eight ratio coordinates.
    for k in range(1, 9):
        j = 9 - k
        slope = -sp.binomial(-sp.S.Half, j - 1) * (-1) ** (j - 1) / 2
        assert slope == j * sp.binomial(sp.S.Half, j) * (-1) ** j and slope
    r2, r3, r4 = sp.symbols("r2 r3 r4")
    r = 1 + y * v + r2 * v**2 + r3 * v**3 + r4 * v**4
    # The S factor has no linear term and does not enter these derivatives.
    rows = {
        j: (-1) ** j
        * sp.binomial(sp.S.Half, j)
        * sp.expand(j * r ** (j - 1)).coeff(v, 9 - j - 3)
        for j in (5, 6)
    }
    assert not sp.expand(rows[5] - 40 * y * rows[6] / 9)
    print("Shear, eight h9 pivots and the Vieta cancellation checked.")


def escape():
    # Coefficients after the SECOND rescaling, by the largest positive root.
    a = -Q(715, 8064)
    h = root([1] + [0] * 11, [1, 0, 0, a, 0, 0, -a * a, 0, 0, 0, 0])
    assert h[9] == lc * w**6 * (w**3 - 1)
    U = 2 * (h[10] // w)
    V = 2 * (h[11] // w) - h[10]
    assert U[3] == -Q(40, 256) * a**2
    assert V[4] == -Q(50, 256) * a**2 and V[1] == a**3 / 2
    assert U(1) == Q(470899, 2080899072)
    assert V(1) == -Q(58952881, 1048773132288)
    assert V[1] == -Q(365525875, 1048773132288)
    # 1 < kappa < 21/20 and |V(1)|+kappa U(1)<|V[1]|.
    assert 1 < Q(25, 24) < Q(21, 20) ** 2 and 40 * Q(21, 20) < 50
    assert abs(V(1)) + Q(21, 20) * U(1) < abs(V[1])
    # Six bounded nodes first, then the largest positive root.
    for signs in product((-1, 1), repeat=6):
        changes = sum(i != j for i, j in pairwise(signs))
        score = sum((-1) ** (i + 1) * s for i, s in enumerate(signs))
        if changes <= 4:
            assert score >= -4
        if changes <= 2 or (changes == 3 and signs[-1] == 1):
            assert score >= -2
    # The all-real case has a (+,-) extension with at most three changes.
    for n in (7, 8, 9):
        for signs in product((-1, 1), repeat=n):
            ext = (1,) + signs + (-1,)
            if sum(i != j for i, j in pairwise(ext)) <= 3:
                assert sum((-1) ** (n - i) * s for i, s in enumerate(signs)) >= -2 - (
                    n % 2
                )
    print("Escaping cubic, leading signs and alternating counts checked.")


def query(f, g):
    a, b = f, (f.derivative() * g) % f
    value = 0
    while b:
        if (a.degree() + b.degree()) % 2:
            value += 1 if a.leading_coefficient() * b.leading_coefficient() > 0 else -1
        a, b = b, -(a % b)
    assert a.degree() == 0
    return value


def check_example(coef, r):
    h = root([1] + [0] * 7 + [coef, 0, 0, 0], r)
    f = h[9]
    d = 3 * (4 * h[11] - 2 * w * h[10]) ** 2 - 50 * w**2 * h[10] ** 2
    g = f // w
    assert f == w * g and f[9] == lc and g[0] < 0
    assert not d[0] and not d[1] and d[2] > 0 and not h[10][0]
    assert query(g, 1) == query(g, w) == 8
    assert query(g, f.derivative() * d) == -8 and not g.gcd(h[10]).degree()
    return f, d[2]


def examples():
    r = [
        1,
        -1,
        Q(21, 32),
        -Q(107, 300),
        Q(5317, 30720),
        -Q(62091, 800000),
        Q(60642901, 1843200000),
        -Q(930061, 72000000),
        Q(562981419, 131072000000),
        -Q(1, 800),
        Q(2, 3125),
    ]
    f, d2 = check_example(0, r)
    assert f == lc * prod(w - Q(i, 10) for i in (0, 1, 3, 5, 11, 13, 19, 21, 23))
    assert d2 == Q(48, 9765625)

    r = [
        Q(i, 10**10)
        for i in (
            10**10,
            -(10**10),
            3896263037,
            -706866536,
            0,
            -250393829,
            -158412689,
            -96958474,
            109432496,
            -68633952,
            42538422,
        )
    ]
    f, d2 = check_example(Q(218437735, 10**10), r)
    assert f[1] == -Q(427257, 40000000000)
    assert d2 == Q(12475546669633696387432371363, 4 * 10**38)
    assert Q(1, 10) < Q(391, 100) * r[2] / 4
    print(
        "Both limit examples: 8 positive simple roots, 8 negative contributions, D2>0."
    )


if __name__ == "__main__":
    shift()
    escape()
    examples()
