"""B-ANGLE-QOUT arithmetic over Q, supplementary modular checks for monomial targets."""

import b_angle_q as base
import b_angles as ang
import sympy as s
from b_angle_escape import Psi, b, r, x, z


def emp(wts, n):
    if not wts:
        yield ()
        return
    for i in range(n // wts[0] + 1):
        for j in emp(wts[1:], n - i * wts[0]):
            yield (i, *j)


def supports():
    physical = (4, 6, 8, 10, 12, 7, 11, 9)
    bounds = [(4, 0, 1), (4, 1, 0), (3, 1, 1), (5, 0, 1), (5, 1, 0), (5, 1, 0)]
    for m in emp(physical, 33):
        u, x, w, ss, t, y, e, o = m
        if (
            u + x + y + 2 * (w + ss + e) + 3 * t + o > 6
            or sum(a * b for a, b in zip(physical, m)) == 32
            or t >= 2
        ):
            continue
        ex = (
            2 * u + 4 * w + 2 * ss + 6 * t + 2 * e - o,
            2 * x + 2 * ss + 2 * o,
            2 * y + 2 * e + o,
        )
        for i, k in enumerate([3, 6, 2, 1, 5, 0]):
            if not m[k]:
                continue
            d0 = (
                (1, 1, 0)
                if k == 3
                else (1, 0, 1)
                if k == 6
                else (2, 0, 0)
                if k == 2
                else (0, 1, 0)
                if k == 1
                else (0, 0, 1)
                if k == 5
                else (1, 0, 0)
            )
            val = [a - 2 * (b + c) for a, b, c in zip(ex, bounds[i], d0)]
            D = [
                sum(a * b for a, b in zip(val, dr))
                for dr in [(4, 0, 4), (4, 6, 4), (4, 6, 7)]
            ]
            assert max(D[: 2 if i == 5 else 3]) <= 0
            if t and o and max(D[: 2 if i == 5 else 3]) == 0:
                assert k == 1 and x == 2
    print("three scales PASS", flush=True)


def zero_flag():
    Z, B, _ = ang.ctx0.gens()
    D = ang.dd
    X = ang.rr
    R = ang.fp(ang.r1)
    L = ang.dl
    P = s.Poly(3 * (256 * Psi), x, r, z, b, domain="ZZ")
    F = (
        sum(
            int(c) * (X**i) * (R**j) * (D ** (3 - i - j)) * (Z**k) * (B**v)
            for (i, j, k, v), c in P.terms()
        )
        - 3 * L * D**3
    )
    z0 = ang.re(ang.op(ang.fp(ang.a3)))[0]
    b0 = -z0 * z0 / 2 + 2 * z0 - ang.fl.arb(5) / 6
    for tau in [0, 10]:
        R1 = F + 3 * tau * L * D**3
        wpoly = sum(
            int(c) * b ** int(j) for (i, j, _), c in R1.terms() if 2 * i + 3 * j == 30
        )
        assert s.discriminant(wpoly, b) != 0
        K = (
            256 * Psi
            + (tau - 1) * (b * b - 6 * b * z + 4 * b - z**3 + 6 * z**2 - 5 * z + 1)
        ).subs({r: 3 * z / 8, b: -(z**2) / 2 + 2 * z - s.Rational(5, 6)})
        assert (
            s.degree(s.gcd(3 * z**3 - 6 * z**2 + 9 * z - 4, s.discriminant(K, x)), z)
            == 0
        )
        for i in [0, 1]:
            pairs = [ang.op(R1.resultant(R1.derivative(k), 1 - i), i) for k in [0, 1]]
            G = pairs[0].gcd(pairs[1])
            vals = [(f.degree(), m) for f, m in G.factor()[1]]
            assert sorted(vals) == ([(1, 2)] if i == 0 and tau else []) + [
                (3, 6),
                (6, 6),
            ]
            roots = ang.re(G)
            assert any((v - (b0 if i else z0)).contains(0) for v in roots)
            if i == 0 and tau:
                assert G(-1) == 0 and not ang.ev(R1, ang.fl.arb(-1), b0).contains(0)
    print("zero physical flag PASS", flush=True)


P, H, X, Y, J, A = s.symbols("P H X Y J A")
M = s.Matrix(
    [
        [
            2 * (-3 * b * z + 6 * b + 6 * z**2 - 10 * z + 3),
            -6 * b - 3 * z**2 + 12 * z - 5,
        ],
        [-6 * b - 3 * z**2 + 12 * z - 5, 2 * (b - 3 * z + 2)],
    ]
)
g = s.Matrix([4 * b + z**3 - 5 * z + 2, -3 * b + 4 * z - 2])
R0 = 2 * b - 2 * z + s.Rational(6, 7)
HH = (3 * z - 2) * b + z**3 - 4 * z**2 + 3 * z - s.Rational(4, 7)
L = b**2 + (4 - 6 * z) * b - z**3 + 6 * z**2 - 5 * z + 1
psi = 256 * Psi - L
U = s.Matrix([Y / 8, r])
W = s.Matrix([X - 1, J])
f = s.expand(
    (
        H * HH
        + 8 * P * R0
        + 8 * (P * U + W).dot(g)
        + 8 * U.dot(M * W)
        - 2 * psi.subs(x, Y / 8)
    ).subs(z, A - 1)
)
G = f.diff(b)
assert G.diff(b) == 0
sol = s.solve([G.diff(r), G.diff(J)], r, J)
G0 = s.factor(G.subs(sol))
W0 = s.factor(f.diff(A).subs(sol).subs(b, 0))

U = 3 * G0 + H * G0.diff(H) + P * G0.diff(P)
a0 = s.solve(G0.diff(X), A)[0]
eq = [f.subs(A, a0) for f in [G0.diff(Y), G0.diff(A), U]]
out = s.solve(eq, [P, X, H], dict=True)[0]
sub = {A: a0, **out}
fx, fy = [
    s.factor(row.subs(sol).subs(b, 0))
    for row in [f.diff(X) + 3 * f.diff(J), f.diff(Y) + 3 * f.diff(r) / 8]
]
M = X * (fx - 3 * W0) - Y * (fy + (120 - 15 * P) * W0 / 40)
Q = H * W0 + 20 * G0


def finite():
    assert (
        s.expand(
            G0
            - (
                3 * A * H
                - 6 * A * X * Y
                - 40 * A
                - 5 * H
                - 5 * P * Y
                - 20 * P
                - 40 * X
                - Y**3
                + 60 * Y
                + 240
            )
        )
        == 0
    )
    assert (
        s.factor(s.linear_eq_to_matrix(eq, P, X, H)[0].det() + 600 * (Y + 4) ** 2 / Y)
        == 0
    )
    assert s.linsolve([f.subs(Y, -4) for f in eq], H, X, P) == s.EmptySet
    assert all(s.cancel(f.subs(out)) == 0 for f in eq)
    g1, g2, g3 = [s.cancel(f.subs(sub)).as_numer_denom()[0] for f in (Q, M, H - 5 * P)]
    assert s.degree(s.gcd(g1, g2), Y) == 0
    assert s.Poly(g1, Y, modulus=65521).gcd(s.Poly(g3, Y, modulus=65521)).degree() == 0
    assert s.expand(W0.subs({A: s.Rational(5, 3), Y: -4, X: -H / 8, P: H / 4})).coeff(
        H
    ) == s.Rational(1, 3)
    assert s.factor(f.diff(b, X) + 3 * f.diff(b, J) + 40 + 6 * A * Y) == 0
    assert (
        s.factor(
            f.diff(b, Y) + 3 * f.diff(b, r) / 8 + 5 * P + 6 * A * X - 60 + 3 * Y**2
        )
        == 0
    )
    assert s.expand(8 * (-18 - 6 * Y / 8 + 2 * sol[r])) == -120
    assert s.expand(-18 * P - 6 * (X - 1) + 2 * sol[J] + 114) == 120 - 15 * P
    print("t critical compatibility PASS", flush=True)


def pole():
    Z = s.Symbol("Z")
    sub = {b: -(Z**2) / 6, z: Z, x: -1, r: s.Rational(15, 2)}
    assert s.expand(psi.diff(x).subs(sub)).coeff(Z, 3) == -4
    assert s.expand(psi.diff(r).subs(sub)).as_poly(Z).degree() <= 2
    assert 5 * (-4) - 216 + 768 - 4 == 528
    gg = base
    g = s.expand(gg.F[0].subs(gg.o, 2))
    letters = (gg.u, gg.v, gg.w, gg.s, gg.d, gg.e)
    assert s.groebner(
        [g, *[g.diff(i) for i in letters]], *letters, order="grevlex"
    ).contains(s.Integer(1))
    print("large w and finite poles PASS")


def full_shape():
    import sympy as sp
    from b_angle_out import L0, F, t, u, v, w, z
    from b_angle_out import s as ss
    from flint import fmpz_mat, nmod_mat

    prime = 65521
    Z = (u, z, w, ss, t)
    V = [sp.Poly(f.subs(v, 1), *Z).clear_denoms()[1] for f in F]

    def wei(m, W):
        return sum(i * j for i, j in zip(W, m))

    def col(m):
        return wei(m, [2, 2, 4, 5, 6]) % 3

    def mon(W, n):
        if not W:
            yield ()
            return
        for j in range(n // W[0] + 1):
            for m in mon(W[1:], n - W[0] * j):
                yield (j, *m)

    def md(n, W=(1, 1, 2, 2, 3)):
        M = [m for m in mon(W, n) if col(m) == 1]
        idx = {m: i for i, m in enumerate(M)}
        rows = []
        for p in V:
            k = max(wei(m, W) for m in p.monoms())
            c = col(p.monoms()[0])
            assert all(col(m) == c for m in p.monoms())
            for mm in mon(W, n - k):
                if (col(mm) + c) % 3 != 1:
                    continue
                rows.append(
                    {
                        idx[tuple(i + j for i, j in zip(mm, m))]: int(v)
                        for m, v in p.terms()
                    }
                )
        goal = {idx[m]: int(v) for m, v in sp.Poly(L0.subs(v, 1), *Z).terms()}
        return M, rows, goal

    M, rows, goal = md(16)
    assert len(M) == 854 and len(rows) == 1446
    A = nmod_mat(len(rows) + 1, len(M), prime)
    for i, row in enumerate(rows):
        for j, c0 in row.items():
            A[i, j] = c0
    assert A.rank() == 849
    for j, c0 in goal.items():
        A[len(rows), j] = c0
    assert A.rank() == 849
    cols = [i for i, m in enumerate(M) if m[3] >= 8 or m[1] >= 11]
    assert set(cols).isdisjoint(goal)
    mat = fmpz_mat([[row.get(i, 0) for i in cols] for row in rows])
    ns, n = mat.nullspace()
    assert n == 5 and (mat * ns).is_zero() and ns.rank() == 5
    print("full cubic rank PASS", flush=True)


if __name__ == "__main__":
    full_shape()
    supports()
    zero_flag()
    finite()
    pole()
