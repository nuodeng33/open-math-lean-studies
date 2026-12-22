"""Small exact checks for REFLECTION-RANK. Run with assertions and SymPy."""

import sympy as sp

Z = sp.Symbol("Z")


def identities():
    C, T, U, P, D, V, w, p, q, r, rho = sp.symbols("C T U P D V w p q r rho")
    t = sp.Symbol("t")

    def out(c, h, u, b):
        return c * h * (h + q * c + u) + h * b + rho * c

    deriv = sp.expand(
        out(C - 2 * t * D, T + t * V, U + t * w, P + t * p) + t * r
    ).coeff(t, 1)
    K = C * V - D * T
    J = K - 3 * q * C * D / 2
    rhs = (
        2 * T * J
        + q * C * K
        + w * C * T
        + U * (K - D * T)
        + P * V
        + p * T
        - 2 * rho * D
        + r
    )
    assert sp.expand(rhs - deriv) == 0
    assert (
        sp.expand(
            deriv.subs(D, 1)
            - (
                T * (2 * (C * V - T) + (w - 3 * q) * C - U + p)
                + (q * C + U) * (C * V - T)
                + P * V
                - 2 * rho
                + r
            )
        )
        == 0
    )
    print("odd differential and both reductions agree")


def matrix(D, R, alpha, beta, V, nu, W):
    C = sp.expand(D * R + alpha * Z + beta)
    T = sp.expand(V * (R - nu) + alpha * Z**3 + W)
    K = sp.expand(C * V - D * T)
    J = sp.expand(K - nu * C * D)
    assert sp.degree(J, Z) <= 4
    assert sp.expand(V - C).coeff(Z, 3) == 0
    assert sp.rem(T, V, Z) == alpha * Z**3 + W
    F = 2 * T * J + sp.Rational(2, 3) * nu * C * K
    H = K - D * T
    cols = [C * T, Z**2 * H, Z * H, H, Z**2 * V, Z * V, V, T, D, sp.Integer(1), F]
    return sp.Matrix(
        [[sp.expand(f).coeff(Z, i) for f in cols] for i in range(10, -1, -1)]
    )


def checks():
    D = Z**2 + 2 * Z + 3
    R = Z**2 + 3 * Z + 1
    V = Z**4 + 5 * Z**3 + 2 * Z**2 + 3 * Z + 4
    A = matrix(D, R, 1, 5, V, 3, Z**2 + 2)
    assert A[:4, :4].det() == 1 and A.det() == -79796
    print("full augmented determinant", A.det())
    for W, order, wit in [(0, 5, 36), (Z, 6, 44)]:
        B = matrix(D, R, 0, 0, sp.expand(D * R), 3, W)
        assert B[:4, :4].rank() == 3
        assert B[4:, 4:10].rank() == order
        alt = B[:4, [1, 2, 3, 10]].det()
        assert alt == wit
        print("upper augmented determinant", alt, "low rank", order)
    # Independent small specialization with the column of rho, -2D.
    G = matrix(Z**2, Z**2, 1, 0, Z**4 + Z + 1, 0, Z)
    G[:, 8] *= -2
    assert G.det() == 12
    print("second determinant with column -2D", G.det())


if __name__ == "__main__":
    identities()
    checks()
