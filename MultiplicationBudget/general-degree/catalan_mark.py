"""Rational verification of the marked five-product inverse at 44.

Run with Python 3.10+ and SymPy. Use assertions.
"""

from math import comb

from sympy import QQ, Matrix, Poly

from pencil_44 import X, coordinates, ell, example, plus, poly, square_data, take

if not __debug__:
    raise RuntimeError("enable assertions")


def res(A, B):
    return A.rem(B).nth(B.degree() - 1) / B.LC()


def truncations(Y, P, b):
    """Return polynomial parts of X^9 C and X^21 R. No radicals."""
    c9 = sum(
        (
            (-b) ** i
            * (comb(2 * i, i) // (i + 1))
            * (poly(X**9) * Y ** (i + 1)).quo(P ** (2 * i + 1))
            for i in range(8)
        ),
        poly(0),
    )
    r21 = sum(
        (
            (-b) ** i
            * comb(2 * i + 1, i)
            * (poly(X**21) * Y ** (i + 1)).quo(P ** (2 * i + 2))
            for i in range(5)
        ),
        poly(0),
    )
    # Check the two formal identities to the claimed orders by multiplication.
    assert (c9 * (poly(X**9) * P + b * c9) - poly(X**18) * Y).degree() < 9 + 24
    # The missing part of C starts at -10 and hence does not affect R to -21.
    assert (r21 * (poly(X**9) * P + 2 * b * c9) - poly(X**21) * c9).degree() < 9 + 24
    return c9, r21


def solve(Y, P, b, V):
    c9, r21 = truncations(Y, P, b)
    M = Matrix([[(r21 * q).nth(21 - i) for q in V] for i in range(1, 7)])
    vals = M.inv() * Matrix([c9.nth(9 - i) for i in range(1, 7)])
    u0 = plus(V, vals)
    tails = [c9.nth(9 - i) - (r21 * u0).nth(21 - i) for i in range(1, 10)]
    assert tails[:6] == [0] * 6
    G = c9.quo(poly(X**9)) - (r21 * u0).quo(poly(X**21))
    F = P + b * G + u0 + poly(vals[0] ** 2)
    gap = Y - F * G
    assert gap.degree() <= 17 and gap.nth(17) == tails[6]
    return F, G, gap, M.det(), tails, vals


def graph(Y, P, b, V):
    """The last twelve tests are performed after matching all six readouts."""
    F, G, gap, _, _, _ = solve(Y, P, b, V)
    w, r = take(gap, V)
    tail = [3, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17]
    assert all(r.nth(i) == 0 for i in range(45) if i not in tail)
    actual = F * G + plus(V, w)
    assert Y == actual + r
    return actual, Matrix([actual.nth(i) for i in tail])


def main():
    H, L, F, G, Y, roots = example(1)
    T = H * L
    V = [T, H, L, poly(X**2), poly(X), poly(1)]
    P = take(F + roots[0] * G, V)[1]
    h = res(H, L)
    r0, r1, r2 = [res(Y ** (i + 1), H * P ** (2 * i + 1)) for i in range(3)]
    assert (h, r0, r1, r2) == (-4, 36, 12, -4) and r2 == h
    b = -roots[0]
    other = r1 / (2 * h) - b
    assert (b, other) == (-3, QQ(3, 2))
    print("h and residues", h, r0, r1, r2)
    for beta in (b, other):
        assert r0 - r1 * beta + 2 * h * beta**2 == 0
        c9, _ = truncations(Y, P, beta)
        A = c9.quo(poly(X**9))
        assert take(A, coordinates(H, L))[1].is_zero
        p, delta, r, s, _, certify = square_data(H, L, P, A)
        assert r.degree() == s.degree() == 5
        g = r.gcd(s).monic()
        F0, G0, w, det, residual, vals = solve(Y, P, beta, V)
        assert take(G0 - A, V)[1].is_zero
        print("b, gcd, det, obstruction at -7", beta, g.as_expr(), det, residual[6])
        if beta == b:
            assert det == -QQ(848, 3) and residual[6] == residual[8] == 0
            assert g == Poly(ell * (ell - 6), ell, domain=QQ)
            assert all(
                certify(a) and p.subs(ell, a) > 0 and delta.subs(ell, a) != 0
                for a in [0, 6]
            )
            assert F == F0 and G == G0 and take(w, V)[1].is_zero
            assert vals[0] == 675 and vals[5] + vals[0] ** 2 == 6
        else:
            assert det == -QQ(3710, 3) and residual[6] == -QQ(74116428277, 534240)
            assert g == Poly(ell, ell, domain=QQ)

    actual, base = graph(Y, P, b, V)
    assert actual == Y
    # An independent exact deformation of all nine free middle coordinates.
    # No lower constraints are fed into the inverse for a deformed target.
    direction = poly(sum((-1) ** i * (i + 1) * X**i for i in range(18, 27)))
    orig = take(G, V)[1]
    changes = []
    for tau in [1, 2, 3]:
        Z = Y + direction * tau
        f, g, _, _, _, _ = solve(Z, P, b, V)
        assert take(g, V)[1] == orig and take(f - P - b * g, V)[1].is_zero
        actual, y = graph(Z, P, b, V)
        assert take(actual - f * g, V)[1].is_zero
        assert solve(actual, P, b, V)[:2] == (f, g)
        changes.append(y - base)
    a, c, d = changes
    assert c != 2 * a and d == 3 * (c - a)
    print(
        "PASS: second-mark and linear eliminations agree; full tail and real chart deformation recovered."
    )


if __name__ == "__main__":
    main()
