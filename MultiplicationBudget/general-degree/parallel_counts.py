"""Exact first-parallel-block sign tests at nine and eleven products.

Pure SymPy calculations with rational coefficients. The last checks
substitute all recovered products at once in the univariate quotient.
"""

from sympy import QQ, Matrix, Poly, degree, expand, invert, oo, symbols

x, t = symbols("x t")


def poly(f):
    return Poly(f, t, domain=QQ)


def eliminate(f, columns):
    r = expand(f)
    for v in columns:
        n = degree(v, x)
        r = expand(r - r.coeff(x, n) * v)
    return r


def nine(a, b, c, h, g, i, j, k, l1, A, B, C):
    p = a * a - h
    z = a * b - g
    m = p * b * b - z * z
    u = p * (b * c - j) - A * m
    N = u + z * (i - a * c)
    v = p * (b * N - k * z) - B * m * z
    w = p * (c * N - l1 * z) - C * m * z
    return tuple(map(poly, (z * z * w - u * v, p, z, u, N, v)))


def signs(F, p):
    if F.degree() < 1 or not F.is_sqf or p.is_zero or F.gcd(p).degree() != 0:
        raise ValueError("need a square-free nonconstant and a coprime sign test")
    total = F.count_roots(-oo, oo)
    if p.degree() <= 0:
        return total, total if p.LC() > 0 else 0
    # Refine isolating intervals until p has no root on any of them.
    step = QQ(1, 2)
    while True:
        roots = F.intervals(eps=step)
        if all(p.count_roots(a, b) == 0 for (a, b), _ in roots):
            assert len(roots) == total and all(e == 1 for _, e in roots)
            return total, sum(1 if p.eval(a) > 0 else 0 for (a, _), _ in roots)
        step /= 2


def check_nine(data):
    a, b, c, h, g, i, j, k, l1 = [m + n * t for m, n in data]
    A, B, C = 1, 2, 4
    F, p, z, u, N, v = nine(a, b, c, h, g, i, j, k, l1, A, B, C)
    assert F.degree() == 9 and F.is_sqf and F.gcd(p * z).degree() == 0
    Q = x**4
    H = x**8 + 2 * A * x**6 + 2 * B * x**5 + 2 * C * x**3
    T = x * H
    target = (
        T**2
        + 2 * T * (a * H + b * Q + c * x * x)
        + h * H**2
        + 2 * H * (g * Q + i * x * x)
        + 2 * (j * x**6 + k * x**5 + l1 * x**3)
    )

    def div(f, d):
        return (f * invert(d, F)).rem(F).as_expr()

    mean = T + a * H + b * Q + c * x * x + div(N, z) * x
    D = p.as_expr() * H + z.as_expr() * Q + div(u, z) * x**2 + div(v, z * z) * x
    remainder = eliminate(p.as_expr() * (mean**2 - target) - D**2, [T, H, Q, x**2, x])
    for row in range(19):
        assert poly(remainder.coeff(x, row)).rem(F).is_zero
    values = signs(F, p)
    assert p.degree() == z.degree() == 2 and p.LC() > 0
    assert (F - (C - A * B) * z**5).rem(p).is_zero
    r = p.resultant(z)
    assert (-1) ** values[1] == (-1 if r > 0 else 1)
    print("I", F.as_expr(), "real, split", values, "resultant", r)
    return values


def five(M):
    D = poly(M.det(method="berkowitz"))
    minor = poly(M[:4, :4].det(method="berkowitz"))
    return D, minor


def check_five(data):
    a, b, c, *w = data
    R = x**6 + x**5 + x**3
    H = expand((R + x**4 - 3 * x**2 + 2 * x) * (R + 3 * x**4 + x**2 - 4 * x))
    B = [x, x**2, x**4, R]
    L = R + a * x**4 + b * x**2 + c * x
    indices = [10, 8, 7, 5, 3]

    def red(f):
        v = eliminate(f, [H, *B[::-1]])
        return Matrix([v.coeff(x, n) for n in indices])

    M = Matrix.hstack(*[red(L * z) for z in B], Matrix(w))
    F, q = five(M)
    assert F.degree() == 5 and F.is_sqf and F.gcd(q).degree() == 0
    y = M[:4, :4].adjugate() * Matrix(w[:4])
    u = sum((poly(v) * invert(q, F)).rem(F).as_expr() * b0 for v, b0 in zip(y, B))
    y0 = sum(v * x**i for i, v in zip(indices, w))
    # Above degree eight R Q has terms X^10 + X^9.
    target = H * L + y0 + w[0] * x**9
    r = eliminate((H + u) * L - target, [H, *B[::-1]])
    for k0 in range(19):
        assert poly(r.coeff(x, k0)).rem(F).is_zero
    count = F.count_roots(-oo, oo)
    print("II", F.as_expr(), "real and split", count)
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    pencils_I = [
        [
            (0, -4),
            (-2, -2),
            (-3, -2),
            (2, 5),
            (5, -4),
            (3, 3),
            (-2, 1),
            (-2, 4),
            (1, 5),
        ],
        [
            (8, -5),
            (-7, -3),
            (0, 5),
            (2, -7),
            (-4, -4),
            (5, -7),
            (-7, 2),
            (-7, -5),
            (-5, 6),
        ],
        [
            (1, -10),
            (8, -5),
            (1, 6),
            (7, -1),
            (-4, 9),
            (1, -6),
            (8, -3),
            (-4, 9),
            (9, -6),
        ],
    ]
    pencils_II = [
        (t + 4, 1 - t, 2 - 3 * t, 4 * t, t + 4, 2, t - 1, 4 - t),
        (2 - 3 * t, 1 - 4 * t, 2 * t, 3, 3 - t, 4 * t + 3, -4 * t, -2 * t),
        (4 * t - 1, 3, 3 * t, -2 * t, t - 1, -4 * t - 3, 3 - 2 * t, 4 * t + 4),
    ]
    assert [check_nine(data) for data in pencils_I] == [(1, 0), (1, 1), (3, 2)]
    assert [check_five(data) for data in pencils_II] == [1, 3, 5]
    print("PASS")
