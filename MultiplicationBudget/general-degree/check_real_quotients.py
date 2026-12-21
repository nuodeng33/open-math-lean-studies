"""Direct checks for REAL-QUOTIENTS using long division, no Laurent series code.

All polynomials in X use descending coefficients over Q[z].  z is the
scaling or translation variable. The algebraic checks are finite examples,
not tests of existence of gaps or of the monodromy group.
"""

from math import comb

from flint import fmpq as Q
from flint import fmpq_poly as Poly

Z = Poly([0, 1])
ONE = Poly([1])


def shift(p, h):
    r = len(p) - 1
    hs = [h**i for i in range(r + 1)]
    a = [Poly() for _ in p]
    for i, c in enumerate(p):
        for j in range(r - i + 1):
            a[i + j] += c * comb(r - i, j) * hs[j]
    return a


def quotient(a, b, c):
    # Compute (a times b) div c.
    p = [Poly() for _ in range(len(a) + len(b) - 1)]
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            p[i + j] += ai * bj
    assert c[0] == ONE
    for i in range(len(b)):
        t = p[i]
        for j in range(1, len(c)):
            p[i + j] -= t * c[j]
    return p[: len(b)]


def center(p):
    return shift(p, -p[1] / (len(p) - 1))


def case(r, d, l):
    w = r - 3
    p = [ONE, Poly()] + [ONE * ((i * i + 23 * i) % 41 - 20) for i in range(2, r + 1)]
    # (3) for a fixed change first visible at drop l
    a = [ONE] + [ONE * ((i * i + 3 * i) % 17 - 8) for i in range(1, d + 1)]
    b = a[:l] + [a[l] - 7] + [a[i] + ONE * (2 - i) for i in range(l + 1, d + 1)]
    q = center(quotient(a, shift(p, Z), b))
    for j in range(l + 1, w + 1):
        assert q[j].degree() == j - l
        assert q[j][j - l] == 7 * comb(j - 1, l - 1)
    # (5) both divisors change relative to an arbitrary third one.
    # Scaling the input to put a at 3 changes D_i to z^d D_i(X/z).
    base = [ONE] + [Z**i * (i + 3) for i in range(1, d + 1)]
    m = shift(p, ONE * 3)
    u, v = [
        center(quotient(base, m, [z * Z**i for i, z in enumerate(h)])) for h in (a, b)
    ]
    for j in range(r + 1):
        assert all((v[j] - u[j])[i] == 0 for i in range(l))
        derived = sum(
            (
                p[i][0] * comb(j - i - 1, l - 1) * 3 ** (j - i - l)
                for i in range(j - l + 1)
            ),
            Q(0),
        )
        if l == 1 and j:
            derived -= p[j - 1][0] * Q(r - j + 1, r)
        assert (v[j] - u[j])[l] == 7 * derived
    # First three terms of (6). z=1/t and leading change at l is 7z.
    # Work in the scaled variable, multiplication by z^w removed.
    g = [z * Z**i for i, z in enumerate(a)]
    h = [z * Z**i for i, z in enumerate(b)]
    g[l] = h[l] + 7 * Z ** (l + 1)
    y = shift([z * Z**i for i, z in enumerate(p)], ONE)
    x = center(quotient(g, y, h))[w]
    # Here quotient is applied with a synthetic monomial numerator
    # just to read the first l+2 ratio coefficients by long division.
    ratio = quotient(g, [ONE] + [Poly()] * (l + 2), h)
    err = x - sum((ratio[j] * comb(w - 1, j - 1) for j in range(l, l + 3)), Poly())
    assert all(err[j] == 0 for j in range(l + 3))


if __name__ == "__main__":
    for r, d in [(32, 12), (32, 24), (44, 12)]:
        for l in range(1, d + 1):
            case(r, d, l)
        print("r,d =", r, d, "all first drops 1 through", d, "passed")
