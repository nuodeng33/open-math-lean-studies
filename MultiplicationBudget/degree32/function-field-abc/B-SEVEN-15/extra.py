"""Exact signs used in EXTRA.md. Run python -B extra.py from this directory."""

import sympy as S
from flint import fmpq

from check import A, F, G, P, Q, R, c, d, f, g, lead, poly, pstar, r, red, rows, series

if not __debug__:
    raise RuntimeError("Run with assertions.")


def direction(i):
    """Derivative in L[16-i] at z^16, for i in {3,...,13}."""
    df = [S.S.Zero] * i + [x / 2 for x in f[:-i]]
    dg = [S.S.Zero] * i + [x / 2 for x in g[:-i]]
    return list(map(S.expand, rows(df, dg)))


def bound(h, interval):
    lo, hi = (fmpq(str(t)) for t in interval)
    x = y = fmpq(0)
    for z in poly(h).coeffs()[::-1]:
        vals = x * lo, x * hi, y * lo, y * hi
        x, y = z + min(vals), z + max(vals)
    return x, y


def positive(h, interval):
    lo, _ = bound(h, interval)
    assert lo > 0, (h, interval, lo)


def ordinary():
    # Entries of [P,Q,F,R,G] only depend linearly on these four labels,
    # since the least sum of two of their weights is 20.
    H = 19 * A**3 / 16 - 7 * A * d / 4 + r / 2
    assert direction(10) == [0, 0, -H, 0, A / 4]
    assert direction(11) == [0, 0, d - A**2, 0, S.S.Half]
    assert direction(12) == [0, 0, A, 0, 0]
    assert direction(13) == [0, 0, -1, 0, 0]
    eq = [q.subs(A, 1) for q in (P, Q, R)]
    b = S.groebner(eq, r, c, d, order="grevlex", domain=S.QQ)
    rr, cc, p = b.fglm(order="lex")
    assert S.degree(p, d) == 20 and S.gcd(p, p.diff(d)) == 1
    sub = {r: S.expand(r - rr), c: S.expand(c - cc)}
    assert all(q.free_symbols <= {d} for q in sub.values())

    def act(h):
        # Work in Q[d]/p before multiplying powers of the two eliminants.
        ans = S.S.Zero
        for (i, j), coef in S.Poly(h.subs(A, 1), r, c).terms():
            for var, k in [(r, i), (c, j)]:
                for _ in range(k):
                    coef = S.rem(coef * sub[var], p, d, domain=S.QQ)
            ans += coef
        return S.rem(ans, p, d, domain=S.QQ)

    assert all(not act(h) for h in eq)
    J = S.Matrix(eq).jacobian([r, c, d]).det()
    theta = series(-3 * S.S.Half)[3]
    assert S.gcd(p, act(theta) * act(J)) == 1
    ff, gg, hh = map(act, (F, G, H))
    intervals = S.intervals(p, eps=S.Rational(1, 10**55))
    assert len(intervals) == 8
    for k, sf, sg, sh, sd in [
        (0, 1, -1, 1, 1),
        (1, 1, 1, 1, 1),
        (2, -1, 1, 1, 1),
        (6, -1, 1, 1, 1),
        (7, -1, -1, -1, -1),
    ]:
        I = intervals[k][0]
        for term in [sf * ff, sg * gg, sh * hh, sd * (1 - d)]:
            positive(term, I)
        if k == 1:
            positive(2**11 * ff - (1 - d), I)
        if k == 2:
            positive(hh + ff - (1 - d), I)
        if k == 6:
            positive(4 * gg * hh + ff, I)
        print("R=P=Q=0 direction", k + 1, "signs and bounds passed.")


def exceptional():
    at = {A: 0, r: 0, d: 1}
    assert S.expand(P.subs(at) - pstar / 64) == 0
    assert all(not h.subs(at) for h in lead[1:])
    assert not S.gcd(pstar, S.diff(pstar, c)).has(c)
    piv = S.Matrix(lead).jacobian([A, r]).subs(at)
    theta = series(-3 * S.S.Half)[3]
    Dt = S.Matrix([theta]).jacobian([A, r]).subs(at)
    for j in (3, 4):
        mat = piv[[1, j], :]
        assert S.gcd(pstar, red(mat.det())) == 1

        def vec(k, j=j, mat=mat):
            rhs = S.Matrix(direction(k)).subs(at)
            w = -mat.inv() * rhs[[1, j], :]
            out = rhs + piv * w
            return [
                red(out[2]),
                red(out[7 - j]),
                red((Dt * w)[0] + int(k == 3) * S.S.Half),
            ]

        coeff = [vec(k) for k in (3, 5, 7, 9, 11)]
        print("exceptional", ("R" if j == 3 else "G"), "coefficients", coeff)
        if j == 3:
            X = coeff
        else:
            Y = coeff
    small, _ = [q[0] for q in S.intervals(pstar, eps=S.Rational(1, 10**40))]

    def sign_on(h, interval):
        # All entries here live in the same quadratic field. Products
        # of constants from the two roots must exchange c first.
        positive(red(h).subs(c, d), interval)

    f3, f5, f7, f9, f11 = [v[0] for v in X]
    for h in (f3, -f5, f7, f9, f11):
        sign_on(h, small)
    assert f11 == 1
    # R chart. Check vertices after eliminating u/x^3.
    for W in [-f3 / f7, S.Rational(1, 16)]:
        for V in [0, -f3 - f7 * W]:
            for sg in (-1, 1):
                T = sg * (3 * f3 + f7 * W) / (-f5)
                U = -(f3 + f5 * T + f7 * W + V) / f9
                for col, sign in [(1, 1), (2, -1)]:
                    sign_on(
                        sign * sum(q[col] * x for q, x in zip(X, [1, T, W, U, V])),
                        small,
                    )
    # G chart. Evaluate the larger root at 5/2-c, retain c as smaller.
    Y = [[red(h.subs(c, S.Rational(5, 2) - c)) for h in q] for q in Y]
    M = 256 * f3 + 16 * f7
    m = -16 * f5 / f9
    t3, t5, t7, t9, t11 = [v[0] for v in Y]
    sign_on(t3, small)
    sign_on(2 * t5 + t9 * m / 2, small)
    for E, V in [(M / (4 * f9), 0), (-M / (4 * f9), 0), (0, M)]:
        sign_on(-(4 * t3 + t7 - t9 * E / 2 - t11 * V / 4), small)
    for col, sign in [(1, -1), (2, 1)]:
        _, h5, h7, h9, h11 = [red(q[col] - Y[0][col] * q[0] / t3) for q in Y]
        for v in [0, S.S.One / 4]:
            sign_on(sign * (-h5 - h9 * m * v), small)
        for w, v in [(0, 0), (M / (8 * f9), 0), (-M / (8 * f9), 0), (0, M / 4)]:
            sign_on(sign * (h7 - h9 * w - h11 * v), small)
    print("All signed vertices and guard inequalities passed.")


if __name__ == "__main__":
    ordinary()
    exceptional()
