"""SINGLE-29-44. Exact symbolic formulas only. Run with Python and SymPy."""

import sympy as s

X, lam, c29, c28 = s.symbols("X lam c29 c28")
u, v, eps, zeta = s.symbols("u v eps zeta")
L = X**4
H = X**8 + u * X**6 + v * X**5 + X**3
T = s.expand(H * L)
E = X**2 + zeta * X
S = H + E
D = 2 * S + eps * E
P = s.expand(T**2 - D**2)
N = 17  # Through Y_27 and C_3.


def head(poly, degree):
    poly = s.expand(poly)
    return [poly.coeff(X, degree - j) for j in range(N + 1)]


def multiply(a, b):
    return [s.expand(sum(a[j] * b[i - j] for j in range(i + 1))) for i in range(N + 1)]


def divide(a, b):
    assert b[0] == 1
    out = []
    for i in range(N + 1):
        out.append(s.expand(a[i] - sum(out[j] * b[i - j] for j in range(i))))
    return out


p0 = head(P, 24)
h0 = head(H, 8)
z0 = multiply(head(S, 8), p0)
square = divide(multiply(multiply(z0, z0), z0), head(S, 8))
y0 = [s.S.One]
for i in range(1, N + 1):
    y0.append(s.expand((square[i] - sum(y0[j] * y0[i - j] for j in range(1, i))) / 2))
assert multiply(y0, y0) == square
y0[15] += c29
y0[16] += c28
r0 = divide(divide(y0, p0), h0)[13]
r1 = divide(divide(multiply(y0, y0), multiply(multiply(p0, p0), p0)), h0)[9]
assert r0 == -2 and r1 == 0
print("Symbolic geometric family: r0 = -2, r1 = 0, h = 1")


def candidate(b):
    # C(P+bC) = Y by ordinary triangular inversion, without Catalan formulas.
    out = []
    for i in range(N + 1):
        prod = sum(out[j] * p0[i - j] for j in range(i))
        square = sum(out[j] * out[i - 4 - j] for j in range(i - 3))
        out.append(s.expand(y0[i] - prod - b * square))
    return sum(out[i] * X ** (20 - i) for i in range(N + 1))


def old(poly):
    poly = s.expand(poly)
    for basis in [T, H, L]:
        poly = s.expand(poly - poly.coeff(X, s.degree(basis, X)) * basis)
    return s.degree(poly, X) < 3


for b in [1, -1]:
    gamma = -2 * eps * (L * E + (u * zeta + v) * X**3)
    gamma -= 5 * b**3 * (u * L * X**2 + v * L * X + (1 + 2 * u * v) * X**3)
    G = candidate(b)
    pred = S * T - b * S**2 + gamma + c29 * (X**5 - 2 * u * X**3)
    assert old(G - pred)
print("Both classes checked for arbitrary u, v, eps, zeta, row 29 and row 28")


def sextic(p, w, y, c, e, h1, U, a):
    d = h1 * w - a * U * y
    n = p * (h1 * c - U * e) + 2 * U * w * y
    return 8 * w * y * d**2 + 4 * a * n * y * d - h1 * n**2 - 4 * p * e * d**2


def quartic(p, w, y, c, d, U, J):
    return 4 * (J * w - U * y) * (c * y - d * w) - p * (J * c - U * d) ** 2


A, B, C, F, h, a, U, J = s.symbols("A B C F h a U J")
c = 2 * B * C - U * B**2
d = 2 * B * F - J * B**2
e = 2 * C * F - h * B**2
assert s.expand(sextic(A**2, A * C, A * F, c, e + a * d, h + a * J, U, a)) == 0
assert s.expand(quartic(A**2, A * C, A * F, c, d, U, J)) == 0
print("Universal homogeneous obstructions of degrees 4 and 3 vanish on squares")

t = s.symbols("t")
p_t = 1 + t + t**2
for b in [1, -1]:
    p = 4 + b * lam + lam**2 / 4
    w, y = p, zeta * p
    e = 2 * zeta * p + 5 * b**3 * lam
    one29 = s.cancel(sextic(p, w, y, 0, e, 1, 0, 0) / lam)
    one30 = s.cancel(sextic(p, y, w, 0, e, 1, 0, 0) / lam)
    assert s.expand(one29 + 20 * b**3 * p**3) == 0
    assert s.expand(one30 - zeta**2 * one29) == 0
    assert s.Poly(one29, lam).count_roots(-s.oo, s.oo) == 0
    print("b =", b, "row 29 sextic =", s.factor(one29), "row 30 multiplier = zeta^2")

    w = p + 2 * eps
    y = zeta * w
    c = lam * (2 * eps + 5 * b**3 * u)
    d = lam * (2 * eps * zeta + 5 * b**3 * v)
    one27 = s.cancel(quartic(p, w, y, c, d, u, v) / lam)
    pos = 5 * (p_t + eps / 2) ** 2 + eps**2 * t * p_t
    assert (
        s.expand(one27.subs(lam, 4 * b * t) + 64 * b * (v - zeta * u) ** 2 * pos) == 0
    )
assert (
    s.expand(
        pos
        - (
            (5 - eps**2) * p_t**2
            + eps**2 * (t + 1) ** 2 * p_t
            + 5 * eps * p_t
            + 5 * eps**2 / 4
        )
    )
    == 0
)
print("Row 27 quartic = -64 b (v-zeta*u)^2 times the stated positive polynomial")

# General direction (16).
l1, l2, z1, z2 = s.symbols("l1 l2 z1 z2")


def general(p, w, y, c, d, e, U, J, h):
    wl = l1 * w + l2 * y
    w0 = z1 * w + z2 * y
    ul = l1 * U + l2 * J
    h0 = h + z1 * U + z2 * J
    cl = l1 * c + l2 * d
    z = e + z1 * c + z2 * d
    ll = h0 * wl - ul * w0
    nn = p * (h0 * cl - ul * z) + 2 * ul * w * y
    return 8 * w * y * ll**2 + 4 * nn * w0 * ll - h0 * nn**2 - 4 * p * z * ll**2


c = 2 * B * C - U * B**2
d = 2 * B * F - J * B**2
e = 2 * C * F - h * B**2
assert s.expand(general(A**2, A * C, A * F, c, d, e, U, J, h)) == 0
for b in [1, -1]:
    p = 4 + b * lam + lam**2 / 4
    e = 2 * zeta * p + 5 * b**3 * lam
    assert (
        s.expand(
            general(p, p, zeta * p, 0, 0, e, 0, 0, 1)
            + 20 * b**3 * lam * (l1 + zeta * l2) ** 2 * p**3
        )
        == 0
    )
print("General direction obstruction and its definite base form verified")
