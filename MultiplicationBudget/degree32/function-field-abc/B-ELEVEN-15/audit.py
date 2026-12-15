"""B11 independent sign checks for AUDIT.md.  Same environment as finite.py."""

from itertools import permutations

from finite import A, R, S, a, b, c, d, eq, f, g, k, pc, pstar, r, red, rows, theta
from finite import Poly as fmpq_poly

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


def regular(gb=None):
    a0 = (-R - k * d).subs(A, 1)
    sh = [S.expand(x.subs({A: 1, a: a0})) for x in eq]
    assert not sh[0]
    if gb is None:
        gb = S.groebner(sh[1:], k, r, c, d, order="grevlex", domain=S.QQ).fglm(
            order="lex"
        )
    assert len(gb) == 4 and gb[-1].free_symbols == {d}
    assert all(
        S.expand(z - e).free_symbols <= {d} for z, e in zip([k, r, c], list(gb)[:3])
    )
    p = pc(gb[-1])
    assert p.degree() == 94 and p.gcd(p.derivative()).degree() == 0

    def powers(x):
        out = [fmpq_poly([1])]
        for _ in range(8):
            out.append((out[-1] * x) % p)
        return out

    kk, rr, cc = [powers(pc(S.expand(z - e))) for z, e in zip([k, r, c], list(gb)[:3])]

    def ev(x):
        return (
            sum(
                (
                    kk[i] * rr[j] * cc[h] * pc(v)
                    for (i, j, h), v in S.Poly(x, k, r, c).terms()
                ),
                fmpq_poly(),
            )
            % p
        )

    assert all(not ev(x) for x in sh[1:])
    J = [[ev(S.diff(x, z)) for z in [k, r, c, d]] for x in sh[1:]]
    det = fmpq_poly()
    for perm in permutations(range(4)):
        h = fmpq_poly([1])
        for i, j in enumerate(perm):
            h = h * J[i][j] % p
            if sum(k > j for k in perm[:i]) % 2:
                h = -h
        det += h
    signs = [ev(a0 + k), kk[1], det, ev(theta.subs(A, 1))]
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

    B1, K1, J1, _ = signs
    table = [
        query(t)
        for t in (
            fmpq_poly([1]),
            B1,
            K1,
            B1 * K1 % p,
            J1,
            J1 * B1 % p,
            J1 * K1 % p,
            J1 * K1 * B1 % p,
        )
    ]
    assert table == [24, 4, 6, 2, 0, -4, -2, -6]
    print("94-direction Tarski signs:", table)


def signs(p, functions):
    def horner(z, I):
        l, h = I
        x = y = 0
        for q in S.Poly(z, c).all_coeffs():
            vals = x * l, x * h, y * l, y * h
            x, y = min(vals) + q, max(vals) + q
        assert x > 0 or y < 0
        return 1 if x > 0 else -1

    def find(z, I):
        n, dn = S.cancel(z).as_numer_denom()
        return horner(n, I) * horner(dn, I)

    return [
        tuple(find(z, I) for z in functions)
        for I, _ in S.intervals(p, eps=S.Rational(1, 10**35))
    ]


def curves():
    a0 = -pstar / 64
    cut = {A: 0, d: 1, r: 0, k: 0, a: a0}
    J = eq.jacobian([A, r, k]).subs(cut)

    def minor(I):
        return S.factor(J[[i - 1 for i in I], :].det())

    j134 = minor([1, 3, 4])
    j345 = minor([3, 4, 5])
    j135 = minor([1, 3, 5])
    j34 = S.factor(J[[2, 3], :2].det())
    z = a0 * j34 / j134
    assert signs(j345, [z, -z * S.diff(j345, c)]) == [(1, 1), (-1, 1), (1, 1)]
    print("Septic: 3 real, n coefficients +,-,+, local signs +,+,+.")
    i = [0, 2, 4]

    def solve(rhs):
        w = J[i, :].inv() * rhs[i, 0]
        return red(w[2]), red((J[3, :] * w)[0] - rhs[3])

    k1, g1 = solve(S.Matrix([1, 0, 0, 0, 0]))
    assert signs(pstar, [k1, g1, S.diff(pstar, c) * j135 * g1 * k1]) == [
        (-1, -1, 1),
        (1, -1, 1),
    ]
    expected = {
        3: [(1, -1, 1, 1), (1, 1, -1, -1)],
        5: [(1, -1, -1, -1), (1, 1, -1, -1)],
        7: [(1, -1, 1, 1), (-1, -1, -1, -1)],
    }
    for p in [3, 5, 7]:
        df = [S.S.Zero] * p + [v / 2 for v in f[:-p]]
        dg = [S.S.Zero] * p + [v / 2 for v in g[:-p]]
        dp, dq, df0, dr, dg0 = rows(df, dg)
        k2, g2 = solve(-S.Matrix([dr, dp, dq, 2 * dg0, 4 * df0]).subs(cut))
        slope = red(k1 - k2 * g1 / g2)
        assert all(red(u) for u in [k2, g2, slope])
        test = signs(pstar, [S.diff(pstar, c) * j135 * g1 * slope, slope, -g2 / g1, g2])
        assert test == expected[p]
        print("pstar", p, "kappa, gamma =", k2, g2, "signs", test)


def orientations():
    t, u, m, w = S.symbols("t u m w")
    z = 1 + A * w
    charts = [
        (
            [1 / t, d / t**2, r / t**3, c / t**4, u * t**6 / b, u * t * k / b],
            [a, k, r, c, d, t],
            -1 / b**4,
        ),
        (
            [A / t, 1 / t**2, r / t**3, c / t**4, u * t**6 / b, u * t * k / b],
            [a, A, r, k, c, t],
            1 / (2 * b**4),
        ),
        (
            [A / t, 1 / t**2, r / t**3, c / t**4, u * t**6 / m, u * t * k / m],
            [c, A, r, k, m, t],
            -1 / (2 * m**4),
        ),
        (
            [A / t, d / t**2, 1 / t**3, c / t**4, u * t**6 / b, u * t * k / b],
            [A, d, c, a, k, t],
            -1 / (3 * b**4),
        ),
        (
            [A / t, d / t**2, r / t**3, 1 / t**4, u * t**6 * m / z, u * t * w / z],
            [A, d, r, w, m, t],
            m**7 / (4 * z**4),
        ),
    ]
    for vec, cols, expect in charts:
        raw = S.Matrix(vec).jacobian(cols).det()
        assert not S.cancel(vec[-2] ** 7 / t**48 / raw - expect * u**5 / t**2)
    print("All 5 signed chart factors passed.")


def main(gb=None):
    curves()
    orientations()
    regular(gb)


if __name__ == "__main__":
    main()
