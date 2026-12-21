"""GEOMETRIC-TAIL-44. Exact arithmetic for the shared real C continuation."""

import sympy as s

X, lam = s.symbols("X lam")


def head(poly, degree, count):
    p = s.Poly(s.expand(poly), X)
    return [p.nth(degree - i) if i <= degree else s.S.Zero for i in range(count)]


def multiply(a, b):
    return [sum(a[j] * b[i - j] for j in range(i + 1)) for i in range(len(a))]


def divide(a, b):
    assert b[0] == 1
    out = []
    for i in range(len(a)):
        out.append(a[i] - sum(out[j] * b[i - j] for j in range(i)))
    return out


def root(a):
    assert a[0] == 1
    out = [s.S.One]
    for i in range(1, len(a)):
        out.append((a[i] - sum(out[j] * out[i - j] for j in range(1, i))) / 2)
    return out


def poly(a, d):
    return sum(a[j] * X ** (d - j) for j in range(d + 1))


def neg(a, v, d=4, count=7):
    r = multiply(a, head(v, 12, len(a)))
    return [r[12 - d + i] for i in range(1, count + 1)]


def old(poly):
    for basis in V:
        poly = s.expand(poly - s.expand(poly).coeff(X, s.degree(basis, X)) * basis)
    return poly == 0


L = X**4
H = X**8 + X**3
T = H * L
V = [T, H, L, X**2, X, 1]
S = H + L + X**2
D = 2 * S - 6 * L + X**2 + 3 * X
P = T**2 - D**2
b = 1
mark = -2
Gclass = S * T - b * S**2 - 2 * L * X**2 - 6 * L * X - 5 * X**3
Zdiff = s.sqrt(3) * (S - 4 * L + s.Rational(2, 3) * X**2 + 2 * X)
assert old((T + mark * S / 2) ** 2 - Zdiff**2 - P - mark * Gclass)


def defects(z):
    z2, z1, w4, w2, w1 = z
    Z = S * (P + z2 * X**2 + z1 * X) + w4 * X**4 + w2 * X**2 + w1 * X
    count = 32
    target = head(Z, 32, count)
    sq = divide(multiply(multiply(target, target), target), head(S, 8, count))
    Y = root(sq)
    assert multiply(Y, Y) == sq
    pp = head(P, 24, count)
    C = []
    for i in range(count):
        C.append(
            Y[i]
            - sum(C[j] * pp[i - j] for j in range(i))
            - b * sum(C[j] * C[i - 4 - j] for j in range(i - 3))
        )
    assert old(poly(C, 20) - Gclass)
    R = divide(C, [pp[i] + (2 * b * C[i - 4] if i >= 4 else 0) for i in range(count)])
    mat = s.Matrix([neg(R, r) for r in V]).T
    assert mat[:6, :].det() == -3
    u = mat[:6, :].inv() * s.Matrix(C[21:27])
    G = poly(C, 20) - poly(
        multiply(R, head(sum(v * w for v, w in zip(V, u)), 12, count)), 8
    )
    F = P + b * G + sum(v * w for v, w in zip(V, u)) + u[0] ** 2
    diff = poly(Y[:32] + [s.S.Zero] * 13, 44) - s.expand(F * G)
    assert s.degree(diff, X) <= 17
    result = s.Matrix([diff.coeff(X, i) for i in [17, 16, 15, 14, 13]])
    assert result[0] == C[27] - (mat[6, :] * u)[0]
    return result, Z, F, G


zero = s.zeros(5, 1)
E0 = defects(zero)[0]
J = s.Matrix.hstack(*(defects(s.eye(5)[:, i])[0] - E0 for i in range(5)))
print("Defects at zero", E0.T)
print("Five columns", J)
assert J[0, 0] == 0 and J[0, 1] == s.Rational(3, 2)
assert J[1, 1] == 0 and J[1, 2] == s.Rational(3, 2)
assert J[2, 0] == s.Rational(3, 2)
assert (
    J
    == s.Matrix(
        [
            [0, 3, 0, 0, 0],
            [-6, 0, 3, 0, 0],
            [3, 0, 0, 0, 0],
            [6, 0, 0, 3, 0],
            [3, 0, 0, 0, 3],
        ]
    )
    / 2
)
adjust = -J.inv() * E0
result, Z, F, G = defects(adjust)
assert result == zero
print("Exact compensation (v2,v1,w4,w2,w1)", adjust.T)
print("Exact Z", s.expand(Z))
print("Exact F", s.expand(F))
print("Exact G", s.expand(G))
print("Matched Y through degree 13")


# A = 0. At this state the two mark obstructions have no common root.
U, Jh, h, q, f, m, n, r, g, j = 1, 2, 1, 2, 1, 1, 3, 1, 1, 3
assert U * r - g == 0


def coords(q, f, m, n):
    return [
        q * q,
        q * m,
        q * n,
        2 * f * m - U * f * f,
        2 * f * n - Jh * f * f,
        2 * m * n - h * f * f,
    ]


for b in [1, -1]:
    Rs = coords(1, r, g, j)
    Ds = coords(q, q * r + f, q * g + m, q * j + n)
    Ks = [
        0,
        0,
        0,
        q * m + 5 * b**3 * U,
        q * n + 5 * b**3 * Jh,
        q * (U * n + Jh * m) + 5 * b**3 * (h + 2 * U * Jh),
    ]
    p, w, y, c, d, e = [
        s.expand(x + lam * (b * z + a) + lam**2 * z / 4) for x, z, a in zip(Ds, Rs, Ks)
    ]
    f4 = s.cancel(
        (4 * (Jh * w - U * y) * (c * y - d * w) - p * (Jh * c - U * d) ** 2) / lam
    )
    ell = h * y
    nn = p * (h * d - Jh * e) + 2 * Jh * w * y
    f6 = s.cancel((8 * w * y * ell**2 - h * nn**2 - 4 * p * e * ell**2) / lam)
    assert s.degree(f4, lam) == 4 and s.degree(f6, lam) == 6
    resultant = s.resultant(f4, f6, lam)
    assert resultant != 0
    print("A=0, b =", b, "resultant", resultant)

# q = 0. The first five negative entries fail the span condition.
R0 = divide(head(H + X**2, 8, 20), head(T, 12, 20))
cols = s.Matrix([neg(R0, w, 4, 5) for w in V]).T
extra = s.Matrix(neg(R0, (L + X) ** 2, 4, 5))
assert cols.rank() == 4 and cols[4, :] == s.zeros(1, 6)
assert extra[4] == 2 and cols.row_join(extra).rank() == 5
print("q=0, original and augmented ranks 4, 5")

# The defect response at rows 17,16,15.
a, bb, hh, g, Jh, U, r, d, e = s.symbols("A B h g J U r d e")
u = U + 2 * d
v = Jh + 2 * e
C = hh * r - (u - d) * bb - (v - e) * a
assert (
    s.expand(a * 2 * v - C - a * (2 * v + e) - bb * (2 * u + d) + 2 * u * bb)
    == a * Jh + bb * U - hh * r
)
print("Adjusted row 15 derivative factor verified")
