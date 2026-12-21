"""Exact independent checks of the constant-dominant limiting pencil."""

import sympy as sp


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def check():
    l, t, u, v, h, x, y, i, j, B, C, B3, a = sp.symbols("l t u v h x y i j B C B3 a")
    p = sp.Matrix([x, y])
    q = sp.Matrix([i, j])
    k = sp.Matrix([u, v])

    def third(w):
        return v * w[0] + u * w[1]

    def tilt(w):
        return w - k * third(w) / h

    assert sp.expand(det(tilt(p), tilt(q)) - (1 - 2 * u * v / h) * det(p, q)) == 0
    m = q - t * p
    vl = l * p + 2 * m
    b = sp.Matrix([B, C]) + (l - t) * q + t * (l - 3 * t) * p
    c = B3 + (l - t) * third(q) + t * (l - 3 * t) * third(p)
    w = -2 * vl
    last = 2 * x * y - 4 * c
    H = sp.expand((w[0] * w[1] - 2 * l * l * last) / (2 * h))
    V = -4 * l**2 * b + k * H
    X = sp.expand(det(w, V))
    R = l * (x * m[1] + y * m[0]) + 2 * m[0] * m[1]
    assert sp.expand(H - 4 * (l * l * c + R) / h) == 0
    assert sp.expand(X / 8 - l * l * det(vl, b - c * k / h) + R * det(vl, k) / h) == 0
    assert sp.degree(X, l) == 4 and sp.degree(X, t) == 3
    d = sp.Symbol("d")
    lead = sp.expand(X.subs(l, d * t)).coeff(t, 5)
    assert sp.expand(lead - 8 * d**2 * (d - 2) * (d - 3) * det(p, tilt(p))) == 0
    assert (
        sp.expand(
            X.coeff(t, 3) - 8 * det(p, k) * (4 * x * y - 6 * third(p) * l * l) / h
        )
        == 0
    )
    assert sp.expand(H.coeff(t, 2) - 4 * (-3 * l * l * third(p) + 2 * x * y) / h) == 0
    # The first-square entry is l^2. Check the vector and scalar
    # equations from the signed first difference -l.
    low = p + 2 * m / l
    test = b + a * p / 2 + a * m / l - a**2 * k / 4
    assert (-4 * b - (2 * a * low - a**2 * k) + 4 * test).applyfunc(
        sp.expand
    ) == sp.zeros(2, 1)
    scalar = c + R / l**2 - a**2 * h / 4
    assert sp.expand(last - (2 * low[0] * low[1] - h * a**2) + 4 * scalar) == 0
    # Coefficient at infinity after removing the automatic linear factor.
    N = -4 * (v * b[0] - u * b[1])
    T = -4 * (w[1] * b[0] - w[0] * b[1])
    Delta = v * w[0] - u * w[1]
    R1 = l * l * N * N - T * Delta
    top = sp.Matrix([sp.expand(z).coeff(l, 3) for z in V])
    assert (top + 4 * tilt(q + t * p)).applyfunc(sp.expand) == sp.zeros(2, 1)
    assert sp.expand(sp.expand(R1).coeff(l, 4) - 16 * det(k, q + t * p) ** 2) == 0
    # Two old shifts and the orientation factors.
    s, b0, z = sp.symbols("s b0 z")
    assert sp.Matrix([1 / s, s**2 / (2 * b0)]).jacobian([s, b0]).det() == 1 / (
        2 * b0**2
    )
    for si in (1, -1):
        for ti in (1, -1):
            vals = {z: si, t: ti, b0: ti}
            assert sp.sign(((-1 / b0) ** 13 * z / (2 * t)).subs(vals)) == -si
    print(
        "tilt, limiting real position, quartic coefficients and both large-root scales passed"
    )
    print("infinite position and two orientation comparisons passed")


if __name__ == "__main__":
    check()
