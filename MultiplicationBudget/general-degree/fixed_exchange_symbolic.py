"""Symbolic checks for the exchange component. Requires SymPy."""

from sympy import Matrix, Rational, cancel, expand, resultant, symbols

a, b, d, e, t, k, r, h = symbols("a b d e t k r h")


def q(A, B, C, D):
    return Matrix(
        [A * A, 2 * A * C, 2 * A * D, 2 * B * C - B * B, 2 * B * D, 2 * C * D - B * B]
    )


L = Matrix(
    [
        [0, 0, -2, -1, 0, 1],
        [-2, 1, 1, 1, Rational(-1, 2), 0],
        [Rational(1, 3), 0, 0, 0, -Rational(1, 2), 0],
    ]
)
K = Matrix([-3, -8, 0, 1, -2, 1])
J1 = Matrix([0, -1, 0, 1, 0, 1])
J2 = Matrix([0, -1, 1, 0, 0, 2])
assert L[:, [1, 4, 5]].det() != 0
E = Matrix.hstack(K, J1, J2)
assert E.rank() == 3 and L * E == Matrix.zeros(3)
J = L * q(a, b, a + d, -b + e)
assert (J.subs({d: 0, e: 0}) - Matrix([0, 0, a * a / 3 + b * b])).applyfunc(
    expand
) == Matrix.zeros(3, 1)
assert (
    expand(
        J[:2, :].jacobian([d, e]).subs({d: 0, e: 0}).det() - 4 * (a * a - a * b + b * b)
    )
    == 0
)
p = a * a - 3 * t
P = 1 - t / p
S = q(a, b, a, -b) + t * K
v = a * b * (2 / P - 1)
# Substitute (A,B,C,D)=(h, v/h, h P,-ab/h), h^2=p.
D = (q(h, v / h, h * P, -a * b / h) - S).applyfunc(lambda f: cancel(f.subs(h**2, p)))
assert D[0] == D[1] == D[2] == 0 and cancel(D[3] - D[5]) == 0
assert (
    cancel(
        D[5]
        - D[4] / 2
        - t * (2 * a * b / p - 2 * (a * b / p) ** 2 * (2 - P) / P**2 - 2)
    )
    == 0
)
F = (r - 1) * k * k + (r + 1) ** 2 * (k - 1)
G = (3 * r - 1) * (1 - k * (1 + r)) - k * k
f = 9 * r**5 + 54 * r**4 + 104 * r**3 + 44 * r**2 - 32 * r - 48
assert expand(resultant(F, G, k) + r * r * f.subs(r, r - 1)) == 0
print("Normal projection, tangent determinant, square elimination and resultant. PASS")
