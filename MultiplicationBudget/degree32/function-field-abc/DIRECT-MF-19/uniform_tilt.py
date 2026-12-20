"""Exact local calculations for UNIFORM-TILT.md."""

import sympy as sp
from tilted_ten import K, R, S, a, b, c, ctx, one, v, zero


def jacobians():
    # Coefficients of 1/h and S*/h, where h denotes the square root series K.
    inv = [one]
    for j in range(1, 16):
        inv.append(-sum((K[i] * inv[j - i] for i in range(1, j + 1)), zero))
    L = [sum((S[i] * inv[j - i] for i in range(j + 1)), zero) for j in range(16)]
    d = [one, zero, a, b, c]
    for j in (11, 12, 13, 15):
        assert [2 * K[j].derivative(k) for k in (0, 1, 2)] == [
            L[j - i] for i in (2, 3, 4)
        ]
        assert 2 * v * K[j].derivative(3) == K[j] - sum(
            d[i] * L[j - i] for i in range(5)
        )
        for k in range(11):
            z = k + j - 15
            if z < 0:
                assert not K[j].derivative(4 + 15 - k - 2)
                assert not K[j].derivative(18 + 10 - k)
            else:
                assert 2 * K[j].derivative(4 + 15 - k - 2) == sum(
                    d[i] * inv[z - i] for i in range(min(4, z) + 1)
                )
                assert 2 * K[j].derivative(18 + 10 - k) == -v * inv[z]
    print("Shape partials and eleven pairs of conormal entries OK.")
    # At fixed shapes and prescribed K11,K12,K13,K15, the pivots are 1 at rows
    # that can be maintained by changing R9,R8,R7,R5 and 1/2 at the other rows.
    for i in (*range(7, 14), 15):
        j = 4 + i - 2
        if i in (11, 12, 13, 15):
            assert L[i].derivative(j) == one / 2
            assert (
                L[i].derivative(18 + i - 5) == v / 2
                and K[i].derivative(18 + i - 5) == -v / 2
            )
        else:
            assert L[i].derivative(j) == one / 2
    print("Eight independent triangular coefficients OK.")


def ranks():
    a, b, c, d, e = sp.symbols("a b c d e")
    mat = sp.Matrix([[c, b, a], [d, c, b], [e, d, c]])
    tail = mat.det().expand()
    assert sp.Poly(tail, e).degree() == 1
    assert sp.gcd(tail.coeff(e), tail.subs(e, 0)) == 1
    assert mat[:2, :2].det() == c**2 - b * d
    assert mat[:2, [0, 2]].det() == b * c - a * d
    assert sp.gcd(tail, mat[:2, :2].det()) == 1
    print("Irreducibility and guard minors OK.")


def line():
    t, z = sp.symbols("t z")
    s = [sp.Symbol("s" + str(i)) + sp.Symbol("d" + str(i)) * t for i in range(11)]
    r = sp.symbols("r2:11")
    base = sp.symbols("b2:11")

    def rel(den):
        e = [1, 0] + [x + y * t / den for x, y in zip(base, r)]
        a = s[2] - e[2]
        b = s[3] - e[3]
        c = s[4] - e[4] - a * e[2]
        return (a, b, c), [
            sp.cancel(s[j] - e[j] - a * e[j - 2] - b * e[j - 3] - c * e[j - 4])
            for j in range(5, 11)
        ]

    # Here E_j=base_j+r_j/t.
    p, rows = rel(t**2)
    out = [sp.cancel(t**3 * row).expand() for row in rows]
    assert max(sp.degree(g, t) for g in out) <= 4
    assert out[1].coeff(t, 0) == -(r[0] ** 3)
    assert out[1].subs(r[0], 0).coeff(t, 1) == r[1] ** 2
    assert out[3].subs({r[0]: 0, r[1]: 0}).coeff(t, 1) == r[2] ** 2
    # Constant v. E_j and S_j are both affine in t.
    p, rows = rel(1)
    assert max(sp.degree(g, t) for g in rows) <= 3
    assert sp.expand(rows[1].coeff(t, 3) + p[2].expand().coeff(t, 2) * r[0]) == 0
    A, B, C, D, E = sp.symbols("A B C D E")
    poly = (
        1
        + (A + B * t) * z**2
        + (C + D * t) * z**3
        + (E - B**2 * t**2 / 2 + sp.Symbol("F") * t) * z**4
    )
    assert (poly**2).expand().coeff(z, 6).coeff(t, 3) == -(B**3)
    print("Four- and three-point bounds for a conormal line OK.")


def constant_B():
    # A component at a fixed guard B would have to reach v=0.
    A, C = sp.symbols("A C")
    for den in (1, 3, 5):
        args = list(ctx.gens())
        args[1] = S[3] / den
        F, Hh = [K[i].compose(*args) for i in (11, 13)]

        def head(f, d):
            assert all(m[0] + 2 * m[2] <= d for m in f.monoms())
            selected = [(m, u) for m, u in f.to_dict().items() if m[0] + 2 * m[2] == d]
            assert all(sum(m) - m[0] - m[2] == m[5] == 1 for m, _ in selected)
            return sum(sp.Rational(str(u)) * A ** m[0] * C ** m[2] for m, u in selected)

        p, q = head(F, 4), head(Hh, 5)
        assert sp.gcd(p.subs(A, 1), q.subs(A, 1)) == 1
        if den != 3:
            assert p.subs({A: 0, C: 1}) != 0
        else:
            assert F.degrees()[2] == 1 and Hh.degrees()[2] == 2
            assert (
                Hh.derivative(2).derivative(2) / 2
                == (-a * S[3] - 3 * v * R[0] + S[2] * S[3] - S[5]) / 16
            )
            assert F.derivative(2).derivative(9) == one / 4
    print("All three constant-B guard exclusions OK.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    jacobians()
    ranks()
    line()
    constant_B()
