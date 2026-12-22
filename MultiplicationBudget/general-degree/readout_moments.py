"""Symbolic checks of the common minor calculation. Uses only SymPy."""

from sympy import Matrix, Poly, Rational, expand, symbols

if not __debug__:
    raise RuntimeError("run with assertions enabled")

u, v, w, l, j, a, b, c, s, t = symbols("u v w l j a b c s t")
register = {8: (1, 0), 12: (1, 1), 20: (2, 1), 24: (2, 2), 44: (4, 3)}
pivots = {
    "B": (20, 12, 8),
    "C": (24, 12, 8),
    "7": (24, 20, 12, 8),
    "39": (44, 24, 20, 12, 8),
}


def series(u, v, w, x4):
    return [1, 0, u, v, x4, w]


def product(left, right):
    return [expand(sum(left[i] * right[r - i] for i in range(r + 1))) for r in range(6)]


def matrix(k, e, head):
    A, B = register[e]
    G = A * (k - 1) - B * k
    r, q = Rational(G, k - 1), Rational(B, k - 1)
    x, y = r * u + q * a, r * v + q * b
    z = (
        Rational(A, k) * c
        + Rational(G, k) * (a - k * u) * (b - k * v) / (k - 1) ** 2
        + x * y
    )
    columns = [1, u, v, u * v]
    m = Matrix(
        [
            [Poly(entry, u, v).coeff_monomial(term) for term in columns]
            for entry in (1, x, y, z)
        ]
    )
    assert expand(m.det() - r * r * Rational(G * (G + k), (k - 1) ** 2)) == 0
    assert m.det() != 0
    mm = m.subs({a: head[2], b: head[3], c: head[5] - head[2] * head[3]})
    return mm


def main():
    # Compute with formal descending polynomials, including independent
    # lower-pivot changes at drop four and a zero at drop five.
    registers = {8: series(u, v, w, s)}
    L = series(l, j, 0, t)
    T = product(registers[8], L)
    T[4] += symbols("t4")
    registers[12] = T
    for e, A, B in [
        (20, 8, 12),
        (24, 12, 12),
        (44, 20, 24),
        (56, 44, 12),
        (32, 20, 12),
    ]:
        h = product(registers[A], registers[B])
        h[4] += symbols(f"z{e}")
        registers[e] = h
    assert registers[32][5] == product(registers[8], registers[24])[5]
    for case, degs in pivots.items():
        k = len(degs)
        data = registers[12 * k - 4]
        assert len({e - d for e in degs for d in [0, 2, 3, 5]}) == 4 * k
        for e in degs:
            block = Matrix([registers[e][r] for r in [0, 2, 3, 5]])
            M = matrix(k, e, data)
            assert (
                (M * Matrix([1, u, v, u * v]) - block).applyfunc(expand).is_zero_matrix
            )
        print(case, "all", k, "diagonal blocks agree")
    # Check A and the two formulae for the twelve.
    p, q = symbols("p q")
    T = series(u + l, v + j, w + u * j + v * l, t)
    Y = product(T, series(p, q, 0, s))
    Y = product(Y, Y)
    a0, b0, c0 = Y[2], Y[3], Y[5] - Y[2] * Y[3]
    x0, y0 = T[2:4]
    assert (
        expand(T[5] - (2 * x0 * y0 - (b0 * x0 + a0 * y0) / 2 + c0 / 2 + a0 * b0 / 4))
        == 0
    )
    Z = registers[32]
    assert (
        expand(
            T[5] - (-2 * x0 * y0 + Z[3] * x0 + Z[2] * y0 + (Z[5] - 2 * Z[2] * Z[3]) / 3)
        )
        == 0
    )
    assert expand(w - T[5] + u * y0 + v * x0 - 2 * u * v) == 0
    controls = Matrix([1, u, v, u * v])
    offset = Matrix(symbols("w0:4"))
    corner = controls.row_join(Matrix.zeros(4, 1)).col_join(offset.row_join(controls))
    for i in range(4):
        for j0 in range(4):
            assert corner[[i, 4 + j0], :].det() == controls[i] * controls[j0]
    for power in (1, 2):
        assert (
            len({2 * i + 3 * j0 for i in range(power + 1) for j0 in range(power + 1)})
            == (power + 1) ** 2
        )
    print("A and B/C equations, mixed minors, exponents PASS")


if __name__ == "__main__":
    main()
