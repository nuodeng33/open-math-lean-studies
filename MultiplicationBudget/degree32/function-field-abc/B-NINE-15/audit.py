"""Exact orientation and boundary calculations for AUDIT.md."""

from itertools import permutations

from check9 import A, B, D, F, G, H, P, Q, R, S, Y, Z, b, c, d, eq, fmpq_poly, pc, r

# check9 adds the sibling B-SEVEN-15 directory to sys.path.
from check import f, g, series  # isort: skip

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


def regular():
    sh = [x.subs(A, 1) for x in eq]
    gb = S.groebner(sh[1:], r, b, c, d, order="grevlex", domain=S.QQ).fglm(order="lex")
    print("gb ready")
    p = pc(gb[-1])
    assert p.degree() == 63 and p.gcd(p.derivative()).degree() == 0

    def powers(x):
        out = [fmpq_poly([1])]
        for _ in range(6):
            out.append((out[-1] * x) % p)
        return out

    rr, bb, cc = [powers(pc(S.expand(z - e))) for z, e in zip([r, b, c], list(gb)[:3])]

    def ev(x):
        return (
            sum(
                (
                    rr[i] * bb[j] * cc[k] * pc(v)
                    for (i, j, k), v in S.Poly(x, r, b, c).terms()
                ),
                fmpq_poly(),
            )
            % p
        )

    assert all(not ev(x) for x in sh[1:])
    J = [[ev(S.diff(x, z)) for z in [r, b, c, d]] for x in sh[1:]]
    det = fmpq_poly()
    for perm in permutations(range(4)):
        h = fmpq_poly([1])
        for i, j in enumerate(perm):
            h = h * J[i][j] % p
            if sum(k > j for k in perm[:i]) % 2:
                h = -h
        det += h
    signs = [bb[1], ev(sh[0]), det, ev(series(-3 * S.S.Half)[3].subs(A, 1))]
    assert all(p.gcd(x).degree() == 0 for x in signs)

    def query(t):
        a = p
        h = t * p.derivative() % p

        def variation(x, y):
            return (
                (1 if x[x.degree()] * y[y.degree()] > 0 else -1)
                if (x.degree() + y.degree()) % 2
                else 0
            )

        result = 0
        while h:
            h = h / abs(h[h.degree()])
            result += variation(a, h)
            a, h = h, -(a % h)
        return result

    B1, H1, J1, _ = signs
    table = [query(t) for t in (fmpq_poly([1]), B1, H1 * J1 % p, H1 * J1 * B1 % p)]
    assert table == [17, -3, 1, 5]
    print("Sturm-Tarski sums 1,b,HJ,bHJ:", table)


def walls():
    l, m, k, t, u = S.symbols("l m k t u")
    h, j = S.symbols("L14 L13")
    pt = {A: 0, d: 0, r: 1, c: 0, b: S.Rational(5, 8)}
    M = S.Matrix([H, Z, Y, B]).jacobian([A, d, c, b]).subs(pt)
    assert M.det() == -S.Rational(125, 512)
    # Weight-2 target response, after eliminating 4 rows.
    assert (g[9] / 2 - (f[6] + A * f[5]) / 8).subs(pt) == -S.S.One / 64
    assert (
        S.expand((D - Z / 8).subs({**pt, A: l * t, c: 5 * l * t / 4})).coeff(t, 2)
        == S.Rational(5, 8) ** 2 * l**2 / 40
    )
    delta = S.S.One / 40 * (l * pt[b]) ** 2 - h / 64 + pt[b] * m / 8
    assert S.expand(512 * delta - 5 * l**2 + 8 * h - 40 * m) == 0
    ga = G + (h * g[9] + j * g[8]) / 2
    alpha = (35 * A**3 - 60 * A * d + 24 * r + 12 * h * A - 8 * j) / 128
    assert S.expand(ga).coeff(c, 2) == alpha
    assert S.diff(G, c) * 4 == R
    assert S.expand(S.diff(G, r) * 4 - P + A * R) == 0
    assert S.expand(S.diff(G, d) * 4 - Q + A * (P - A * R) + d * R) == 0
    assert S.expand(F).coeff(c, 3) == A / 2
    assert S.expand(P).coeff(c, 2) == S.Rational(3, 4)
    assert S.expand(Q).coeff(c, 2) == -9 * A / 8
    assert S.discriminant(G.subs({A: 1, d: 0, r: 0}), c) == S.Rational(9269, 4194304)
    slope = -3 * S.diff(alpha, d) / 4 + 9 * A * S.diff(alpha, r) / 8
    assert S.expand(2 - 8 * slope / A) == -S.Rational(5, 2)

    def determinant(out, variables):
        return S.factor(S.Matrix(out).jacobian(variables).det())

    assert determinant(
        [1 / t, d / t**2, r / t**3, c / t**4, u * t**6 / b], [t, r, b, c, d]
    ) == u / (b**2 * t**5)
    assert determinant(
        [A / t, d / t**2, 1 / t**3, c / t**4, u * t**6 / b], [A, d, c, b, t]
    ) == 3 * u / (b**2 * t**5)
    assert determinant([A, d, r, 1 / t, u * t**3 * k], [A, d, r, k, t]) == u * t
    print("Boundary coefficients, orientations and finite n=0 identities passed.")


if __name__ == "__main__":
    walls()
    regular()
