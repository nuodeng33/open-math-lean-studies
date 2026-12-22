"""Independent replay for FREE-SEVEN-56.md. Run with assertions enabled.
SymPy handles polynomial divisions at the first five gates. python-flint
checks the high map and the two signs of the residual discriminant.
"""

from random import Random

import sympy as sp
from flint import fmpq_mat, fmpz_mat, fmpz_poly


def sixth_division():
    x, l, m, n, c = sp.symbols("x l m n c")
    W = x**6 + x**5 + l * x**4 + m * x**2 + n * x + c
    P = sp.div(x**14, W, x)[0].expand()
    P -= P.coeff(x, 0)
    R = (x**14 - P * W).expand()
    f = P.coeff(x, 6) - P.coeff(x, 5)
    g = P.coeff(x, 3)
    h = R.coeff(x, 5) - R.coeff(x, 6)
    j = R.coeff(x, 3)
    assert sp.expand(f - (2 - 3 * l)) == 0
    first = {l: sp.Rational(2, 3)}
    assert sp.expand(g.subs(first) - (2 * m + sp.Rational(1, 3) - n)) == 0
    first[n] = 2 * m + sp.Rational(1, 3)
    assert sp.expand(81 * h.subs(first) - (81 * m**2 + 162 * m + 40)) == 0
    assert sp.expand(81 * j.subs(first) - (27 * c - 108 * m**2 - 111 * m - 19)) == 0
    print("49 triangular system PASS")


def quartic_divisions():
    x, t, u, a, b, m, d, y, A, B, lam = sp.symbols("x t u a b m d y A B lam")
    f, g, k, i, j, l, n = sp.symbols("f g k i j l n")
    xi, D, r = sp.symbols("xi D r")
    Q = x**4 + t * x**3
    L = x**5 + u * x**3
    T = (
        x**14
        + f * x**12
        + g * x**11
        + k * x**10
        + i * x**9
        + j * x**8
        + l * x**6
        + n * x**3
    )
    W = Q + A * x**2 + B * x + lam
    quot = sp.div(T, W, x)[0].expand()
    z = {s: quot.coeff(x, s) for s in range(3, 11)}
    assert z[10] == 1 and z[9] == -t
    assert sp.expand(z[8] - (f + t**2 - A)) == 0
    assert sp.expand(z[7] - (2 * t * A - B - f * t + g - t**3)) == 0
    assert z[6].coeff(lam) == -1

    def lead(poly, change, degree, value):
        # Change the small parameter to its reciprocal r.
        poly = sp.Poly(sp.expand(poly.subs(change)), r)
        assert poly.degree() <= degree
        assert sp.expand(poly.nth(degree) - value) == 0

    # 56
    p = z[7]
    v = z[6].subs(lam, 0) - a * p
    G = (z[3] - t * z[4] - u * z[5] - b * p).subs(lam, v).expand()
    lead(G, {A: r, B: D * r**2}, 4, 2 * a * D**2 - D)
    assert sp.expand(sp.rem(L, W, x).coeff(x, 3) - (u + t**2 - A)) == 0
    print("56 quartic system PASS")

    # 48. Compare actual product modulo Q, X^2, X, 1.
    C = x**8 + 2 * t * x**7 + m * x**6 + d * L
    V = m + y
    rho = V + 6 * t**2 - m
    p = d - 5 * t * m + 2 * t * V + 12 * t**3
    alpha = a * p + 3 * t * d - m * rho
    P = x**10 - t * x**9 + V * x**8 + p * (x**7 + a * x**6 + b * x**3)
    E = d * (6 * t**2 - u) + 2 * t * a * p - (d + 2 * t * m) * rho
    residue = ((C + alpha * Q) * (x**2 - 3 * t * x) + rho * C - P).expand()
    assert sp.degree(residue, x) <= 5 and sp.expand(residue.coeff(x, 5) + E) == 0
    assert sp.expand(sp.div(C, W, x)[0].coeff(x, 3) - t) == 0
    beta = 4 * t * A - 3 * t * f + g - 15 * t**3 + 5 * t * m - d
    assert sp.expand((z[7] - p - 2 * t * (z[8] - V)).subs(B, beta)) == 0
    v = z[6].subs(lam, 0) - a * p - m * (z[8] - V)
    F = (z[5] - d * (z[8] - V)).subs(lam, v).subs(B, beta).expand()
    G = (z[3] - t * z[4] - u * z[5] - b * p).subs(lam, v).subs(B, beta).expand()
    assert sp.degree(F, A) == 2 and F.coeff(A, 2) == 7 * t
    J = (sp.rem(G, F, A) + E * A).expand()
    assert A not in J.free_symbols
    guard = sp.rem(C, W, x).expand().coeff(x, 3).subs(lam, v).subs(B, beta)
    change = {m: r, d: D * r**2, A: xi * r}
    lead(E, change, 2, D * (2 * t * a - u - y))
    lead(F, change, 3, D * (1 - xi))
    lead(J, change, 4, 2 * a * D**2 - 3 * D)
    lead(guard, change, 3, D * (1 - 3 * xi))
    print("48 fourth and fifth systems PASS")


def check55():
    # Leading terms at s -> infinity. The products are formed with
    # Z multiplied by w. Multiply the remaining equations by w^2.
    t, u, a, b, s, p, q = sp.symbols("t u a b s p q")
    f, g, k, i, j, l, n = sp.symbols("f g k i j l n")
    c = -a * s
    d = b - a * s * u
    W = 2 * c - f
    R = g / 2 + s * W
    D = d + R * t
    L = (2 * D + c**2 - s**2 * W - k) / 2
    B = W * s * u + L * t
    U = i / 2 - c * R + B + s * L
    WV = sp.expand(W * (j / 2 - c * D - R**2 / 2 + s * B) + L**2 / 2)
    # Use sparse rows by multiplying through by W^2 in F.
    Y = [0, WV + W * p, W * U, W * D, W * R, W * c, 0, W]
    Z = [0, q, p, B, L, W * s, W, 0]
    T = {6: l, 3: n}

    def F(r):
        return sum(
            Y[k] * Y[r - k] - W * Z[k] * Z[r - k] for k in range(r + 1)
        ) - W**2 * T.get(r, 0)

    def verify(poly, data):
        coeffs = sp.Poly(poly, p, q).as_dict()
        assert coeffs.keys() == data.keys()
        for idx, (degree, value) in data.items():
            term = sp.Poly(coeffs[idx], s)
            assert term.degree() <= degree + 2
            if value is not None:
                assert sp.expand(term.nth(degree + 2) - 4 * a**2 * value) == 0

    verify(
        F(5) - c * F(7) - s * F(6), {(0, 0): (7, None), (1, 0): (3, -1), (0, 1): (2, 3)}
    )
    verify(
        F(3) - t * F(4) - d * F(7) - s * u * F(6),
        {
            (0, 0): (9, -(a**2) / 2),
            (1, 0): (4, None),
            (0, 1): (2, None),
            (2, 0): (-1, -t / (2 * a)),
            (1, 1): (-1, 1 / a),
        },
    )
    print("55 obstruction PASS")


X = fmpz_poly([0, 1])
one = X**0


def chart(z, r, s):
    def row(first, basis):
        return sum(z[k] * v for k, v in enumerate(basis, first))

    t, u, a, b = z[:4]
    Q = X**4 + t * X**3
    L = X**5 + u * X**3 + r * X**6
    H = X**7 + a * X**6 + b * X**3 + s * X**8
    T = X**14 + row(4, [X**i for i in [12, 11, 10, 9, 8, 6, 3]])
    U = [H, L, Q, X**2, X]
    V = [T, *U, one]

    def prod(j):
        return (T + row(j, U)) * (T + row(j + 5, U))

    P = prod(11)
    J = prod(21) - P

    F = P + z[31] * J + row(32, V)
    G = P + z[39] * J + row(40, V)
    return F * G + row(47, [T, H])


def directions(seed, expected_det, expected_sign):
    R = Random(seed)
    z = [one * R.randint(-3, 3) for _ in range(49)]
    z[0] = z[2] = z[31] = one
    z[39] = 0 * one
    assert (z[11] + z[16] - z[21] - z[26])[0]
    move = X**64
    t, u = z[0][0], z[1][0]
    J = []
    S = []
    for j in range(51):
        v = z.copy() + [0 * one, 0 * one]
        v[j] += move
        Y = chart(v[:49], *v[49:])
        J.append([Y[i + 64] for i in range(6, 55)])
        S.append([Y[67] - t * Y[68] - u * Y[69], int(j == 0), int(j == 1)])
    M = fmpz_mat(J[:49])
    assert M.det() % 1009 == expected_det
    extra = fmpz_mat([*J[49:], [1] + [0] * 48])
    residual = fmpq_mat(S[49:] + [[0, 0, 0]]) - extra * M.inv() * fmpz_mat(S[:49])
    L, H, E = residual.tolist()
    p, q, r = H
    x, y, w = L
    x0, y0, w0 = E
    c2 = q * w0 - r * y0
    c1 = q * (w + x0) - r * y - p * y0
    c0 = q * x - p * y
    disc = c1**2 - 4 * c2 * c0
    assert q * c2 and disc * expected_sign > 0
    print(
        "seed",
        seed,
        "high determinant mod 1009",
        expected_det,
        "residual discriminant sign",
        expected_sign,
    )


if __name__ == "__main__":
    sixth_division()
    quartic_divisions()
    check55()
    directions(0, 40, 1)
    directions(5, 65, -1)
    print("PASS")
