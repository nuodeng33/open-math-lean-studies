"""Checks for the common seventh-degree limit of 54, 48, 47.
Symbolic division in SymPy and integer Jacobians in python-flint.
"""

from random import Random

import sympy as s
from flint import fmpz_mat as Z
from flint import fmpz_poly as P

if not __debug__:
    raise RuntimeError("enable assertions")


def limits54():
    x, t, a, b, l, c, d, B, f, g, h, i, j, r, u, k, y, e, w = s.symbols(
        "x t a b l c d B f g h i j r u k y e w"
    )
    W = x**4 + t * x**3 + a * x**2 + b * x + l
    T = (
        x**14
        + f * x**12
        + g * x**11
        + h * x**10
        + i * x**9
        + j * x**8
        + r * x**5
        + u * x**3
    )
    Q = s.expand(s.div(T, W, x)[0])

    def z(i):
        return Q.coeff(x, i)

    f1 = z(5) + 2 * t * z(6) - c * z(7)
    f2 = z(3) - t * z(4) - B * z(6) - d * z(7)
    assert z(7).coeff(b) == -1 and z(8) == f - a + t**2
    assert s.Poly(f1, b).degree() == 1 and s.factor(f1.diff(l)) == 0
    assert s.expand(f1.diff(b) - (2 * a + c - f + t**2)) == 0
    assert s.expand(f2.subs(l, w * b)).coeff(b, 2) == 2 * w - 4 * t
    assert s.Poly(f2.subs(l, w * b), b).degree() == 2
    assert s.expand(z(6).subs(l, w * b)).coeff(b) == 2 * t - w
    assert s.Poly(z(6).subs(l, w * b), b).degree() == 1
    Ce = x**6 + (-2 * t + e * y) * x**5 + B * x**3 + e * k * (x**8 + 2 * t * x**7)
    quotient, rem = s.div(Ce, W, x)
    assert s.expand(quotient).coeff(x, 3) - t * s.expand(quotient).coeff(x, 4) == 0
    res = s.expand(rem).coeff(x, 3)
    assert s.factor((e * res.subs({b: 1 / e, l: w / e})).cancel().subs(e, 0)) == -1
    # Write h_i for e times the two effective high rows at i=7,8.
    h7, h8 = s.symbols("h7 h8")
    lam = h8 / e - 1 / (e * k) + 6 * t**2
    aa = -2 * t + e * y
    eq1 = aa - 5 * t - k * (h7 - 2 * t * h8 - 12 * t**3 * e)
    eq2 = B - k * c * h7 - 6 * t**2 * aa + (2 * t + aa) * lam
    f0 = {h7: -1, h8: 0, e: 0}
    assert s.expand(eq1).subs(f0) == k - 7 * t
    assert s.factor(s.cancel(eq2).subs(f0) - (B + k * c + 12 * t * t * t - y / k)) == 0
    print("54 and 48 leading systems, division pivots and first derivatives PASS")


def limits47():
    x, t, a, _b, l, c, d, B, f, g, h, i, j, k, r, u, h7 = s.symbols(
        "x t a b l c d B f g h i j k r u h7"
    )
    W = x**2 - 3 * t * x + l
    T = (
        x**14
        + f * x**12
        + g * x**11
        + h * x**10
        + i * x**9
        + j * x**8
        + k * x**5
        + h7 * x**3
    )
    C = x**8 + 2 * t * x**7 + r * l * (x**6 + a * x**5 + B * x**3)
    q, _r0 = s.div(T - u * l**3 * C, W, x)

    def z(j):
        return s.expand(q).coeff(x, j)

    i0 = z(10) - r * l - 2 * t**2
    j0 = z(9) - r * l * (a + t) - 2 * t * i0
    f0 = (
        z(7)
        - r * l * (B + j0 + a * i0)
        - 2 * t * (z(8) - r * l * (t * a + i0) - 2 * t * j0)
    )
    h7 = z(7) - 2 * t / (r * l) * z(6)
    f1 = z(5) - a * z(6) - c * h7
    f2 = z(3) - t * z(4) - B * z(6) - d * h7
    equations = [s.Poly(s.cancel(l * r * y), l) for y in [f0, f1, f2]]
    assert [f_.degree() for f_ in equations] == [3, 4, 5]
    F = [s.factor(poly.LC() / r) for poly in equations]
    rc = {r: 1, a: -2 * t, u: -2}
    assert all(s.expand(v.subs(rc)) == 0 for v in F)
    mat = s.Matrix(F).jacobian([a, r, u]).subs(rc)
    assert s.factor(mat.det()) == 98 * t**2
    print("47 leading equations", F)
    v = s.Matrix([pol.all_coeffs()[1] / r for pol in equations])
    a1, r1, u1 = [s.factor(y) for y in -mat.inv() * v.subs(rc)]
    assert a1 == B + 7 * c * t + 12 * t**3
    pol = s.Poly(s.expand(r * l * z(8) - z(6)), l)
    assert pol.degree() == 3 and pol.LC().subs(rc) == 0
    assert s.factor(s.Poly(s.cancel(r * l * h7), l).LC().subs(rc)) == 7 * t
    assert s.Poly(s.expand(z(10)), l).LC() == -1
    assert s.expand(z(9)).coeff(l) == -6 * t
    v8 = s.factor((r1 + u1 + pol.all_coeffs()[1].subs(rc)) / (7 * t))
    assert s.factor(14 * t * v8 + c + f + 59 * t**2) == 0
    nn = (
        -B * r * l
        + r * l * t**3
        - 2 * r * l * t * i0
        + r * l * j0
        - r * l * a * t**2
        + r * l * a * i0
        - t**5
        + 2 * t**3 * i0
        - t**2 * j0
        + t * i0**2
        - 2 * i0 * j0
    )
    poly = s.Poly(s.expand(nn), l)
    assert poly.degree() == 2 and s.factor(poly.LC().subs(rc)) == 7 * t
    print("47 determinant, fourth product and effective variations PASS")


X = P([0, 1])


def chart(z):
    t, B, c, d, f = z[:5]
    Q = X**4 + t * X**3
    C = X**6 - 2 * t * X**5 + B * X**3
    H = X**7 + c * X**5 + d * X**3
    L = X**8 + 2 * t * X**7 + (B + 7 * t * c + 12 * t**3) * X**5
    l, a, b = z[50:]
    C += 14 * t * a * L
    H += ((t * X**9 - X**10) * 2 - (f + c + 3 * t**2) * X**8) * l
    H -= 14 * b * t * (X**9 + 4 * t * X**8)

    def row(i, basis):
        return sum(z[i + k] * v for k, v in enumerate(basis))

    T = X**14 + row(4, [X**j for j in [12, 11, 10, 9, 8, 5, 3]])
    U = [C, Q, X**2, X]
    V = [H, *U]
    M = T + row(11, V)
    R = H + row(16, U)
    N = row(20, V)
    K = row(25, V)
    P = M**2 - N**2 + z[30] * (R**2 - K**2)
    J = M * R - N * K
    W = [J, T, *V, X**0]
    F = P + row(31, W)
    G = P + row(39, W[:-1])
    return F * G + row(46, [J, T, H, C])


def check(seed):
    rng = Random(seed)
    z = [P([rng.randint(-3, 3)]) for j in range(50)] + [P([])] * 3
    z[0] = P([1])
    z[30] = P([1])
    t = z[0][0]
    M = []
    for i in range(53):
        w = z.copy()
        w[i] += X**64
        F = chart(w)
        M.append(
            [int(F[3 + 64] - t * F[4 + 64]), int(i == 0)]
            + [int(F[64 + j]) for j in range(5, 55)]
        )
    d = Z([v[2:] for v in M[:50]]).det()

    def tau(i, j):
        return Z(M[:50] + [M[i], M[j]]).det()

    def third(i):
        return Z([v[1:] for v in M[:50] + [M[i]]]).det()

    t1, t2, t3 = [third(i) for i in (50, 51, 52)]
    u = tau(50, 51)
    v = tau(50, 52)
    w = tau(51, 52)
    determinants = [u, u + v, v + w, w, t1, t1 + t2, t1 + t2 + t3]
    assert d and all(determinants)
    print("High determinant", d)
    print("Checks modulo 1009", [int(m) % 1009 for m in determinants])
    assert 2 * z[2][0] - z[4][0] == -3
    print("55 twelfth-row guard", 2 * z[2][0] - z[4][0])


if __name__ == "__main__":
    limits54()
    limits47()
    check(2)
    print("PASS")
