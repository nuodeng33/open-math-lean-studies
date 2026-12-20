"""Second-order unfolding of the B branch. No floating point arithmetic."""

import sympy as sp

from b_quartic_small import pivots
from b_quartic_variable import ae, be, ce, j, k, l, quotient, reduce_terms, t

# Old j -> j**3, old k -> j**2*k. Set the reduction constants to -1
# for the positive coefficient majorants; actual signs are immaterial.
eps = j**5 * k * l
L = j**12
err = L**2 * k**12
X = eps**63 * l**12
F = [1, eps**33 / L, eps**42 / L**2, X]


def mul(A, B):
    # Build the monomial table before applying weights.
    out = [sp.Integer(0)] * 4
    for i, f in enumerate(A):
        for n, g in enumerate(B):
            if not f or not g:
                continue
            U = [sp.Integer(0)] * 4
            V = [sp.Integer(0)] * 4
            U[i] = V[n] = sp.Integer(1)
            remainders = reduce_terms(U, V)
            for d, coef in enumerate(remainders):
                coef = sp.sympify(coef).subs(
                    {j: j**3, k: j**2 * k, ae: -1, be: -1, ce: -1}, simultaneous=True
                )
                out[d] += f * g * coef
    return out


def check(f, i, lo, hi, extra=False, raw=False, want=None):
    p = sp.Poly(sp.expand(f), t)
    assert p.degree() <= hi
    for n in range(lo, hi + 1):
        r = p.nth(n)
        degree = 0 if raw else max(0, [8, 6, 6, 4][i] - n)
        den = F[i] * L**degree * (err if extra else 1)
        assert all(v >= 0 for v in sp.Poly(r, j, k, l).coeffs())
        top = quotient(r, den, lambda a, b: a == 0)
        if not extra:
            assert sp.expand(top - (1 if n == want else 0)) == 0, (i, n, top)


def target():
    S = [
        t**4 + sum(eps ** (48 - 12 * n) * t**n for n in range(3)),
        eps**45 + eps**33 * t + eps**40 * t**2,
        eps**42 * (1 + t + t**2),
        X * (1 + t + t**2) + X * eps**12 * (1 + t),
    ]
    Y = mul(S, S)
    for i in range(3):
        Y[i] += sum(eps ** (96 - 3 * i - 12 * n) * t**n for n in range(4))
    Y[3] += X * eps**12 * t**2 + eps**75 * t + eps**87
    Y[0] -= t**8
    Y[3] -= 2 * t**4 * X * (1 + t + t**2)
    check(Y[0], 0, 2, 7, extra=True)
    check(Y[3], 3, 0, 6, extra=True)
    # The factor 2 in the actual linear rows comes from squaring.
    for i, n in [(1, 5), (2, 4)]:
        check(Y[i] / 2, i, 1, 7, want=n)


def sources():
    assert sp.cancel(F[1] * F[2] / X - err) == 0
    for i in [1, 2]:
        for n in [1, 2, 3]:
            for v in [1, 2, 3]:
                c = [0] * 4
                h = [0] * 4
                c[n], h[v] = F[n], F[v]
                check(mul(c, h)[i], i, 0, 2, raw=True)
    # For the two output equations keep all purely 0 and 0-times-3
    # contributions exact. Bound the other products without cancellation.
    D0 = 1 + t + t**2
    Q0 = sum(L ** (5 - i) * t**i for i in range(6))
    D = [0, F[1] * (1 + t), F[2] * (1 + t), X]
    P = [0, F[1] * (L + t + t**2), F[2] * (L + t + t**2), X * (1 + t)]
    Q = (
        [0]
        + [F[i] * (L**3 + L**2 * t + L * t**2 + t**3 + t**4) for i in [1, 2]]
        + [X * (L + t + t**2 + t**3)]
    )
    N = [0, F[1] * (1 + t), F[2] * (1 + t), X]
    P[3] += X * err * t
    source = mul(P, Q)
    definition = mul(D, [f + g for f, g in zip(P, N)])
    source[3] += X * err * t * Q0
    definition[3] += X * err * t * D0
    check(source[0], 0, 2, 7, extra=True)
    check(source[3], 3, 0, 6, extra=True)
    check(definition[0], 0, 0, 4, extra=True, raw=True)
    check(definition[3], 3, 0, 3, extra=True, raw=True)
    for i in [1, 2]:
        check(source[i], i, 1, 7)
        check(definition[i], i, 0, 4, raw=True)


def coefficients():
    a, b, c, d, r, m, y = sp.symbols("a b c d r m y")
    P = t**3 + a * t**2 + b * t + c
    Q = sp.div(t**8, P, t)[0]
    beta = -sp.expand(P * Q).coeff(t, 2)
    q0 = sp.expand(Q).coeff(t, 0)
    assert sp.expand(q0.subs(c, 0) + a * (a**2 - b) * (a**2 - 3 * b)) == 0
    D = t**2 + d * t + sp.Symbol("E")
    PL = t**3 + y * a * t**2 + y**2 * b * t + y**3 * c
    q = y * a + d / 2
    QL = sp.div(t**8, PL, t)[0]
    W = sp.div(QL, D, t)[0]
    L3 = sp.expand(W + (t + r - 2 * q) * D)
    assert sp.expand(L3.diff(sp.Symbol("E")) - (d + r - y * a)) == 0
    m0 = d * r - 2 * d * y * a - y**2 * a**2
    expr = sp.expand(PL * L3 + (t + r) * QL + y**6 * beta)
    assert sp.expand(expr.coeff(t, 4) - m0) == 0
    assert sp.expand(expr.coeff(t, 5) - (2 * r - 2 * y * a - d)) == 0
    assert sp.expand(L3.coeff(t, 1) - (m0 + y * a * d + y**2 * (2 * a**2 - b))) == 0
    assert sp.expand(L3.coeff(t, 2) - (r - d - 3 * y * a)) == 0
    reduced = (
        P
        * (
            (m + y * a * d + y**2 * (2 * a**2 - b)) * t
            + y * (r - d - 3 * y * a) * t**2
            + 2 * y**2 * t**3
        )
        + y * (r + y * t) * Q
        + y**2 * beta
    )
    R = sp.expand(reduced)
    corrected = (expr - PL * L3.subs(t, 0)).subs(t, y * t)
    assert sp.expand(corrected - y**4 * R.subs(m, m0)) == 0
    assert sp.expand(R.coeff(t, 0) - y * r * q0 - y**2 * beta) == 0
    A1, B1, C1 = [
        sp.cancel(-R.coeff(t, i).coeff(y, 1).subs(c, 0) / m) for i in [3, 2, 1]
    ]
    drift = sp.cancel(
        beta.subs(c, 0)
        + r * sum(q0.diff(i).subs(c, 0) * v for i, v in zip([a, b, c], [A1, B1, C1]))
    )
    for value, expected in [
        (a**2, 3 * a**6 * (1 - r / d)),
        (a**2 / 3, a**6 * (5 + 61 * r / d) / 27),
    ]:
        assert sp.cancel(drift.subs({b: value, m: d * r}) - expected) == 0
    d2 = -2 * m / d
    p1, p2 = m / d, m / d2
    assert sp.cancel((-p2 * p1 / d + p1 * p2 / d2) / (p1 - p2) - sp.Rational(1, 2)) == 0


if __name__ == "__main__":
    target()
    sources()
    pivots()
    coefficients()
    print(
        "Full weighted supports, transverse pivots and both fold coefficients verified."
    )
