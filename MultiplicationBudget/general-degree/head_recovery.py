"""Symbolic test of the common head rule using ordinary polynomial arithmetic."""

from sympy import Matrix, expand, symbols

if not __debug__:
    raise RuntimeError("enable assertions")


# Use reversed coefficients with the leading one in slot zero.
def test():
    z = symbols("z")
    a, b, c, d, e, r, t = symbols("a b c d e r t")
    h4, h2, h1, j = symbols("H4 H2 H1 j")
    H = 1 + a * z**2 + b * z**3 + h4 * z**4 + c * z**5 + h2 * z**6 + h1 * z**7
    L = 1 + d * z**2 + e * z**3
    phi = 1 + r * z**2 + t * z**3
    slots = (4, 6, 7, 9)

    def rows(m):
        return Matrix([expand(m).coeff(z, k) for k in slots])

    for p, q in [(3, 2), (4, 3), (5, 4), (2, 2)]:
        # For the last test the extra factor is the quartic phi.
        B = phi if p == 2 else L
        C = H**p * L**q * (phi if p == 2 else 1)
        shift = H**p * (L**q if p == 2 else L ** (q - 1))
        mat = rows(C + j * z**4 * shift).jacobian([h4, h2, h1, j])
        assert not (mat.free_symbols & {h4, h2, h1, j})
        residue = (
            c
            - a * B.coeff(z, 3)
            - b * B.coeff(z, 2)
            + 2 * B.coeff(z, 2) * B.coeff(z, 3)
        )
        assert expand(mat.det() - p**3 * residue) == 0
        print("determinant", p, q, "=", p**3, "times", residue)


def programs():
    # Forward differences in exact integers. The formal core above is
    # generic. Here we include lower corrections to check all normalizations.
    from sympy import ZZ, Poly

    X = Poly([1, 0], symbols("X"), domain=ZZ)
    S = X**2
    L = X**4 + 2 * S + 3 * X
    J = X**4 + 11 * S + 5 * X

    def make(h4, h2, h1, z):
        H = X**8 + 5 * X**6 + 7 * X**5 + 13 * X**3 + h4 * X**4 + h2 * S + h1 * X
        T = H * L
        u = 2 * T + H + X + S
        v = 3 * T - 2 * H + 5 * X
        R = T + 2 * H + 1
        U1 = T + 2 * H + 2 * X**4 + X
        U2 = T + z * H - 7 * S + 2 * X
        D = H + 4 * X**4 + S + 5 * X
        lower_B = (U1 * D + u) * (U2 + 5) + R
        lower_C = (U1 * U2 + u) * (D + 3) + R
        A = T + 4 * H - 7 * S + 2 * X
        P = U1 * A
        G = (T + 7 * H + X) * (T - X**4) - P  # delta = 1
        W = P - 3 * G + T + 2
        assert G.degree() == 20 and G.LC() == 1
        seven = (P + z * G + u) * (G + v) + R
        a = 3
        B = T + (z - a) * H + 2 * X**4 + 3 * S - 2 * X + 17
        C = P + a * G + u
        E = G + v
        row39 = (C * E + W) * B + W
        row40 = (C * B + W) * E + W
        row42 = (E * B + W) * C + W
        mean = (P + a * G + u) * J + z * P + 5 * G + v
        row43 = mean**2 - W**2 + R
        # At the four rows the monic formal square root agrees with the mean.
        root = X**28
        for k in range(1, 10):
            delta = (row43 - root**2).nth(56 - k)
            if k != 8:
                assert delta % 2 == 0
                root += (delta // 2) * X ** (28 - k)
            else:
                # The unknown 20th row does not contribute to degree 47.
                assert root.nth(27) == 0
        assert all(root.nth(i) == mean.nth(i) for i in (24, 22, 21, 19))
        return Matrix(
            [
                [p.nth(p.degree() - i) for i in (4, 6, 7, 9)]
                for p in (lower_B, lower_C, seven, row39, row40, row42, mean)
            ]
        )

    zero = make(0, 0, 0, 0)
    D = [make(*c) - zero for c in Matrix.eye(4).tolist()]
    for v in ((3, 7, 13, 11), (-2, 5, -9, -17)):
        assert make(*v) == sum((m * c for m, c in zip(D, v, strict=True)), zero)
    h = 13 - 5 * 3 - 7 * 2 + 2 * 2 * 3
    hp = 13 - 5 * 5 - 7 * 11 + 2 * 11 * 5
    for row, p in enumerate((3, 3, 4, 5, 5, 5, 2)):
        A = Matrix([m.row(row).tolist()[0] for m in D]).T
        assert A.det() == p**3 * (h if p != 2 else hp)
    print("Programs B, C, seven and 39, 40, 42, 43. PASS")


if __name__ == "__main__":
    test()
    programs()
