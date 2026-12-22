"""Polynomial checks for OLD-SHIFTS-44. Assertions are required."""

from sympy import Matrix, expand, symbols


def run():
    X, l, m, U, D, h, c, a, b = symbols("X l m U D h c a b")
    L = X**4 + l * X**2 + m * X
    H = L**2 + U * L * X**2 + D * L * X + h * X**3 + c * L + a * X**2 + b * X
    T = H * L
    A, B, C, E = symbols("A B C E")
    v = A * H + B * L + C * X**2 + E * X
    q = Matrix(
        [
            A**2,
            2 * A * C,
            2 * A * E,
            2 * B * C - U * B**2,
            2 * B * E - D * B**2,
            2 * C * E - h * B**2,
        ]
    )
    basis = Matrix([H**2, H * X**2, H * X, L * X**2, L * X, X**3])
    old = (
        B**2 * (H - c * L - a * X**2 - b * X)
        + 2 * A * B * T
        + C**2 * X**4
        + E**2 * X**2
    )
    assert expand(v**2 - q.dot(basis) - old) == 0
    n, r, s, e, f = symbols("n r s e f")
    gram = q.dot(Matrix([n, r, s, e, f, 1]))
    K = Matrix([A, B, C, E])
    G = Matrix(
        [
            [n, 0, r, s],
            [0, -U * e - D * f - h, e, f],
            [r, e, 0, 1],
            [s, f, 1, 0],
        ]
    )
    assert expand(gram - K.dot(G * K)) == 0
    print("square and conormal bilinear form agree")
    F0, G0, first, second, z, d0, n0 = symbols("F0 G0 first second z d0 n0")
    delta = first - second
    jump = ((n0 + z + delta * d0) * (n0 - z - delta * d0) - (n0 + z) * (n0 - z)) / 4
    J = -z * d0 / 2 - delta * d0**2 / 4
    assert expand(delta * J - jump) == 0
    assert (
        expand(
            (F0 - second * J) * (G0 + J)
            - F0 * G0
            - (F0 - second * G0) * J
            + second * J**2
        )
        == 0
    )
    print("two-position motion agrees, with no division left in the step")
    i, j, k, t = symbols("i j k t")
    S = Matrix([1, k, k * U - i, k * D - j])
    guard = e * i + f * j + k * h
    assert expand((G * S)[1] + guard) == 0
    condition = U * e + D * f + h + 2 * e * f
    assert expand((G * Matrix([0, 1, -f, -e]))[1] + condition) == 0
    dif = condition - (h + t * guard + t * (D * i + U * j - k * h))
    assert expand(dif.subs({f: t * i, e: t * j})) == 0
    print("the two necessary kernel equations force zero residue on branch II")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run()
