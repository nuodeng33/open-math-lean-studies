"""Formal independent identities for RESIDUE-PAIR. No numerical seeds."""

from math import comb

from sympy import Matrix, cancel, expand, factor, symbols


def catalan():
    A, Z, D = symbols("A Z D")
    blocks = {}
    for j in range(4):
        for p in range(4 - j):
            for q in range(4 - j - p):
                for e in range(j + 1):
                    a = j - e + p - q
                    if a < 1 or (a == 1 and j + p + q > 1):
                        continue
                    assert not q
                    c = comb(2 * j, j) // (j + 1)
                    c *= (
                        (-1) ** (p + q + e)
                        * comb(2 * j + p, p)
                        * comb(2 * j + q, q)
                        * comb(j, e)
                    )
                    term = c * Z ** (j + 1) * A**p * D ** (1 - j - p)
                    blocks[a, e] = blocks.get((a, e), 0) + term
    assert set(blocks) == {(1, 0), (2, 0), (2, 1), (3, 0)}
    assert expand(blocks[1, 0] - Z * (Z - A)) == 0
    assert expand(blocks[2, 0] - Z * (A * A - 3 * A * Z + 2 * Z * Z) / D) == 0
    assert cancel(blocks[2, 1].subs(Z, A) + A**4 / D**2) == 0
    assert cancel(blocks[3, 0].subs(Z, A)) == 0
    print("Catalan terms by s and beta", {i: factor(u) for i, u in blocks.items()})


def coordinates():
    u, v, w, d, e, x = symbols("u v w d e x")
    H = x**8 + u * x**6 + v * x**5 + w * x**3
    L = x**4 + d * x**2 + e * x
    h = w - u * e - v * d + 2 * d * e
    U, J = u - 2 * d, v - 2 * e
    k = Matrix([U, J])
    l = Matrix([J, U])

    def low(y):
        f = expand(y)
        f = expand(f - f.coeff(x, 8) * H)
        y = expand(f - f.coeff(x, 6) * L * x**2 - f.coeff(x, 5) * L * x)
        return Matrix([f.coeff(x, 6), f.coeff(x, 5), y.coeff(x, 3)])

    a, b, i, j, m, n, c, r, t = symbols("a b i j m n c r t")
    g = Matrix([i, j])
    z = Matrix([m, n])

    def vec(z, t):
        return Matrix([z[0], z[1], t])

    # A^2/D starts with L + k.X + constant + h/X.
    first = L + U * x**2 + J * x + h / x
    second = a * L + m * x**2 + n * x
    assert (low(first * second) - vec(z, l.dot(z))).applyfunc(expand) == Matrix.zeros(
        3, 1
    )

    # Change a to 2c-a in the square.
    def shift(p):
        return p * L + i * x**2 + j * x

    dl = low(shift(2 * c - a) ** 2 - shift(a) ** 2)
    assert (dl - 4 * (c - a) * vec(g - c * k, -h * c)).applyfunc(
        expand
    ) == Matrix.zeros(3, 1)
    # Determinant of the solve for the first mark.
    Q = vec(g - c * k - r * (z - g), -h * c - r * l.dot(z - g))
    det = Q.jacobian([i, j, c]).det()
    assert expand(det + (1 + r) * (h * (1 + r) - r * l.dot(k))) == 0
    # Low part of AB and the triangular readout solve.
    B = b * L + m * x**2 + n * x
    assert (
        low(shift(a) * B) - vec(a * z + b * g - a * b * k, i * n + j * m - h * a * b)
    ).applyfunc(expand) == Matrix.zeros(3, 1)
    n0 = vec(g - c * k, -h * c) / r
    rhs = a * vec(z, 0) + (c - a) * b * vec(k, h) + (r * b + t) * n0
    lhs = low(shift(a) * B) - vec(Matrix([0, 0]), i * n + j * m) + t * n0
    assert (rhs - lhs).applyfunc(expand) == Matrix.zeros(3, 1)
    determinant = Matrix.hstack(vec(z, 0), vec(k, h), n0).det()
    assert cancel(determinant + h * (m * j - n * i) / r) == 0
    print("OK: low limit, square difference, product coordinates, analytic solves")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    catalan()
    coordinates()
