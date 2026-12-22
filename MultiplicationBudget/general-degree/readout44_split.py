"""Exact restrictions for a nonquartet at the outer scale of LOW-READOUT-44."""

import sympy as sp
from flint import nmod_mat

x, z, y, a, b, c, u, v, h = sp.symbols("x z y a b c u v h")
Y7 = (
    36126720 * y**7
    - 6328320 * y**6
    - 86830080 * y**5
    + 96526080 * y**4
    - 91515968 * y**3
    + 80452816 * y**2
    - 37095364 * y
    + 6189981
)
Y2 = 327680 * y**2 + 557568 * y - 53361


def mod(f, p):
    f = sp.Rational(f)
    return int(f.p) * pow(int(f.q), -1, p) % p


def rank(F, G, prime):
    W = F * G - x**44
    P, Q = sp.Poly(F, x), sp.Poly(G, x)
    W = sp.Poly(W, x)
    assert all(mod(W.nth(i), prime) == 0 for i in range(13, 45))
    m, M, V = sp.symbols("m M V")
    p = sp.symbols("p0:12")
    q = sp.symbols("q0:10")
    PF = sum(t * x ** (2 * i + 1) for i, t in enumerate(p))
    QG = sum(t * x ** (2 * i + 1) for i, t in enumerate(q))
    Y = (
        (11 * m + 4 * V) * x**41
        + W.nth(12) * (3 * m + V) * x**9
        + W.nth(8) * (2 * m + V) * x**5
        + M * x
    )
    pol = sp.Poly(PF * G + QG * F - Y, x)
    eq = [pol.nth(i) for i in range(1, 44, 2)]
    eq += [
        p[11],
        p[10] - 6 * m - 2 * V,
        p[9],
        p[8] - P.nth(20) * (5 * m + 2 * V),
        p[7],
        p[3] - P.nth(10) * (2 * m + V),
        q[3] - Q.nth(10) * (2 * m + V),
    ]
    H = sp.linear_eq_to_matrix(eq, (*p, *q, m, V, M))[0]
    r = nmod_mat([[mod(n, prime) for n in row] for row in H.tolist()], prime).rank()
    assert r == 25
    print("Odd rows rank", r, "modulo", prime)


def quartet_correction(k):
    M = z**2 + a * z + y if k == 2 else z**3 + a * z * z + y * z + b
    n = 8 + k
    Q = z**4
    for i in range(1, 5):
        Q -= sp.expand(M * Q**2).coeff(z, n - i) * z ** (4 - i) / 2
    E = sp.expand(M * Q**2).coeff(z, n - 5)
    T = sp.expand(M * (Q**2 - E * z**3))
    assert all(T.coeff(z, i) == 0 for i in range(n - 5, n))
    return Q, E, T.coeff(z, n - 6), T.coeff(z, n - 7)


def run():
    _, E, f, g = quartet_correction(2)
    assert sp.gcd(f.subs(a, 1), g.subs(a, 1)).is_constant()
    assert E.subs(a, 0) == 0
    print("No quadratic cofactor with a nonzero z^3 correction")
    # The linear-cofactor case over a degree-two field for the square.
    H = z + 1
    Q = z**5
    for i in range(1, 5):
        Q -= sp.expand(H * Q**2).coeff(z, 11 - i) * z ** (5 - i) / 2
    Q += (u**2 - sp.expand(H * Q**2).coeff(z, 6)) / 2
    T = sp.expand(H * (Q**2 - z**3 * (u * z + v) ** 2))
    assert all(T.coeff(z, i) == 0 for i in range(6, 11))
    f, g = T.coeff(z, 5), T.coeff(z, 4)
    assert sp.expand(-512 * f - 256 * u * u - 1024 * u * v - 231) == 0
    assert sp.expand(262144 * sp.resultant(f, g, v) - Y2.subs(y, u * u)) == 0
    assert sp.Poly(Y2, y).is_irreducible
    pr = 103
    assert sp.isprime(pr)
    for val in (33, 47, 56, 70):
        assert Y2.subs(y, val**2) % pr == 0
        small = -(256 * val**2 + 231) * pow(1024 * val, -1, pr) % pr
        even = Q.subs({z: x**4, u: val})
        correction = x**6 * (val * x**4 + small)
        rank((x**4 + 1) * (even - correction), even + correction, pr)

    # Cubic cofactor, with all three placements and both square roots.
    Q, E, f, g = quartet_correction(3)
    assert (
        sp.factor(sp.resultant(f.subs(a, 0), g.subs(a, 0), b))
        == sp.Rational(2205, 512) * y**7
    )
    assert f.subs({a: 0, y: 0}) == -sp.Rational(3, 4) * b**2
    f, g = f.subs(a, 1), g.subs(a, 1)
    assert sp.expand(33554432 * sp.resultant(f, g, b) + 3 * Y7) == 0
    assert sp.Poly(Y7, y).is_irreducible
    eq = sp.expand(4 * 512 * f + 1024 * g)
    assert sp.degree(eq, b) == 1 and sp.gcd(eq.diff(b), Y7).is_constant()
    pr = 127
    spec = {a: 1, y: 77, b: 126}
    assert sp.isprime(pr) and Y7.subs(spec) % pr == 0
    assert mod(f.subs(spec), pr) == mod(g.subs(spec), pr) == 0
    assert mod(eq.diff(b).subs(spec), pr) != 0
    even = Q.subs(spec).subs(z, x**4)
    for e in (46, 81):
        assert mod(E.subs(spec) - e**2, pr) == 0
        correction = e * x**6
        for v0 in (34, 36, 58):
            assert (v0**3 - v0**2 + 77 * v0 - 126) % pr == 0
            rank(
                (x**8 + (1 - v0) * x**4 + 77 - v0 + v0**2) * (even - correction),
                (x**4 + v0) * (even + correction),
                pr,
            )
    print("Both rational eliminations and all odd-row checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run()
