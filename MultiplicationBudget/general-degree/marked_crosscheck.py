from sympy import Matrix

from marked_tangent import data, jac

if not __debug__:
    raise RuntimeError("enable assertions")


def evaluate(dat):
    val = []
    for z in range(25):
        L = z**4 + dat[0] * z * z + dat[1] * z
        H = z**8 + sum(dat[i] * z ** (8 - i) for i in range(2, 8))
        T = H * L

        def shift(k, H=H, z=z):
            return dat[k] * H + dat[k + 1] * z**4 + dat[k + 2] * z**2 + dat[k + 3] * z

        G = H * H * (L + dat[16]) + sum(
            (dat[17 + i] * H + dat[24 + i]) * z**i for i in range(7)
        )
        F = (
            (T + shift(8)) * (T + shift(12))
            + dat[31] * G
            + dat[32] * T
            + shift(33)
            + dat[37]
        )
        val.append((F, G, G * z**4 - F, G * z * z, G * z))
    return Matrix(val)


X = Matrix([[i**j for j in range(25)] for i in range(25)]).inv()
M = jac(data)


def extract(v):
    return list(v[:23, 0]) + list(v[:19, 1])


for i in range(38):

    def Z(t, i=i):
        return evaluate([x + t * (i == j) for j, x in enumerate(data)])

    D = (-Z(2) + 8 * Z(1) - 8 * Z(-1) + Z(-2)) / 12
    assert extract(X * D) == list(M[i]), i
w = X * evaluate(data)
for i in range(3):
    assert list(M[i + 38]) == list(w[:23, i + 2]) + [0] * 19
print(
    "Independent exact finite differences, value interpolation and all 41 columns agree."
)


def weak_inverse():
    from sympy import Matrix, Poly, expand, symbols

    x, d, e, u, v, j, w, k, l, s0 = symbols("x d e u v j w k l s0")
    L = x**4 + d * x**2 + e * x
    H = x**8 + u * x**6 + v * x**5 + j * x**4 + w * x**3 + k * x**2 + l * x
    F = Poly(H**2 * (L**2 + (s0 - 2 * j) * L), x)
    h = w - u * e - v * d + 2 * d * e
    J = Matrix([F.nth(i) for i in (18, 17, 15)]).jacobian([j, k, l])
    K = 2 * Matrix(
        [
            [d - u, 1, 0],
            [e - v, 0, 1],
            [-w + 2 * d * e - 2 * u * v, v + 2 * e, u + 2 * d],
        ]
    )
    assert (J - K).applyfunc(expand) == Matrix.zeros(3)
    assert expand(J.det() + 8 * h) == 0
    assert expand(J.inv()[0, 2] * 2 * h + 1).cancel() == 0
    print("Weak recovery matrix and final cofactor correct.")


weak_inverse()
