"""Exact Laurent checks for the h=0 and Theta crossing. Requires SymPy only."""

from sympy import Integer as Z
from sympy import (
    Matrix,
    Poly,
    binomial,
    diff,
    expand,
    factor,
    rem,
    simplify,
    sqrt,
    symbols,
)
from sympy import Rational as Q

if not __debug__:
    raise RuntimeError("enable assertions")


def eq(a, b=0):
    assert expand(a - b) == 0, (a, b, factor(a - b))


def mul(*rows, bound=9):
    vals = {0: Z(1)}
    for row in rows:
        h = {}
        for i, a in vals.items():
            for j, b in row.items():
                if i + j <= bound:
                    h[i + j] = h.get(i + j, 0) + a * b
        vals = {i: expand(a) for i, a in h.items() if a != 0}
    return vals


def power(row, m, bound=9):
    assert row[0] == 1
    tail = {j: a for j, a in row.items() if j}
    h = {}
    p = {0: Z(1)}
    for i in range(bound + 1):
        for j, a in p.items():
            h[j] = h.get(j, 0) + binomial(m, i) * a
        p = mul(p, tail, bound=bound)
    return {j: expand(a) for j, a in h.items() if a != 0}


def get(F, j):
    return F.get(j, Z(0))


def derivative_tests(k):
    d, e, u, v, w, j, q6, q5, q4, q3 = symbols("d e u v w j q6 q5 q4 q3")
    H = {0: 1, 2: u, 3: v, 5: w}
    L = {0: 1, 2: d, 3: e}
    Lp = {**L, 4: j}
    D0 = mul(H, L)
    D = mul(H, Lp)
    for z, a in [(6, q6), (7, q5), (8, q4), (9, q3)]:
        D[z] = get(D, z) + a
    N = mul(power(H, k + 1), power(L, k))
    for i in [4, 6, 7, 8, 9]:
        N[i] = symbols("N" + str(i))
    h = w - u * e - v * d + 2 * d * e
    mu = q3 - e * q6 - d * q5
    T = get(mul(N, power(D, -k)), 9)
    T0 = get(mul(N, power(D0, -k)), 9)
    eq(T, T0 - k * (h * j + mu))
    P = mul(Lp, N, power(D, -(k + 1)), bound=7)
    for i in (1, 2, 3, 5):
        eq(get(P, i))
    A = P[6] + d * P[4]
    B = P[7] + e * P[4]
    eq(diff(A, q6), -(k + 1))
    eq(diff(A, q5))
    eq(diff(B, q5), -(k + 1))
    eq(diff(B, q6))
    _eta, tau, nu = symbols("eta tau nu")
    if k == 4:
        inv = power(Lp, -1, bound=3)
        G = mul(P, inv, bound=3)
        eq(get(G, 1))
        eq(get(P, 5))
        M = Matrix([[4 * get(G, 0), 4 * get(G, 2)], [4 * get(P, 4), 4 * get(P, 6)]])
        eq(M.det(), 16 * A)
    else:
        # With the minus sign removed, multiply by (nu X^2+X+tau)^3.
        x = symbols("X")
        F = 1 + 6 * nu * tau - 3 * d * nu**2 - e * nu**3
        G = P[4] * F + 3 * nu**2 * A + nu**3 * B
        pol = Poly((nu * x * x + x + tau) ** 3, x)
        q = mul(P, power(Lp, -1, bound=7), bound=7)
        eq(sum(pol.nth(i) * get(q, i - 3) for i in range(3, 7)), F)
        eq(sum(pol.nth(i) * get(P, i + 1) for i in range(7)), G)
        Jac = Matrix([F, G]).jacobian([tau, nu]).det()
        eq(Jac, 6 * nu * (6 * nu * A + 3 * nu**2 * B))
    print(k, "Theta, transverse parameters, and gamma leading identities verified")


def simultaneous_head(k):
    m = 3 * k + 2
    g = Q(2 * k + 1, k + 1)
    K = Q(k * (2 * k + 1) * m, 6 * (k + 1) ** 2)
    c1 = -Q(k, k + 1)
    c2 = Q(3 * k * (2 * k + 1), 2 * (k + 1))
    a, b, s, t = symbols("a b s t")
    n4, n6, n7, n8, n9 = symbols("n4 n6 n7 n8 n9")
    L0 = {0: 1, 2: a, 3: b}
    L = {0: 1, 2: a + s, 3: b + t}
    R = {0: 1, 2: a - g * s, 3: b - g * t}
    n5 = -g * m * s * t
    N = mul(power(L0, m), {0: 1, 4: n4, 5: n5, 6: n6, 7: n7, 8: n8, 9: n9})
    H = mul(L, R)
    D = mul(H, L)
    for j in [2, 3, 5]:
        eq(get(mul(power(H, k + 1), power(L, k)), j), get(N, j))
    d, e = L[2], L[3]
    u, v, w = H[2], H[3], H[5]
    eq(w - u * e - v * d + 2 * d * e)
    C = n9 + 2 * a * n7 + 2 * b * n6 + a**2 * n5 + 2 * a * b * n4 + 2 * c2 * s * t * n4
    P = c1 * (n7 + a * n5 + b * n4) + 3 * K * a * s * t
    V = c1 * (n6 + a * n4)
    exact = get(mul(N, power(D, -k)), 9)
    eq(exact, K * (b * s**3 - t**3 - 2 * Q(k, k + 1) * s**3 * t) + P * s + C + V * t)
    sample = {a: 0, b: 1, t: -1 / s, n4: 0, n6: 0, n7: -K * (k + 1) / k, n8: 0, n9: 0}
    at = exact.subs(sample, simultaneous=True) / K
    eq(at, s**3 + 2 * Q(k, k + 1) * s**2 + s + 1 / s**3)
    assert 0 < 2 * Q(k, k + 1) < 2
    print(k, "no-root witness:", factor(at * s**3), "after multiplying by s^3")


def limits():
    X, n, e, t, c, f = symbols("X nu eta tau c f")
    for degree in (44, 56):
        D = X**12 + X**3 + n * X**2 + e * X + t
        r = Poly(rem(X**degree, D, X), X)
        p, q = r.nth(11), r.nth(7)
        if degree == 44:
            eq(p, -3 * t * t - 6 * n * e * t - e**3)
            eq(q, 4 * n)
            for sign in (1, -1):
                sub = {n: 0, e: -1, t: sign / sqrt(3)}
                assert simplify(p.subs(sub)) == simplify(q.subs(sub)) == 0
                assert simplify(diff(p, t).subs(sub)) == -sign * 2 * sqrt(3)
                assert r.nth(10).subs(sub) != 0 and r.nth(9).subs(sub) != 0
        else:
            eq(p, 4 * t**3 + 12 * n * e * t * t + 4 * e**3 * t - 1)
            eq(q, -5 * n**4 - 30 * n * n * e - 10 * e * e - 20 * n * t)
            eq(q.subs(e, 0), -5 * n * (n**3 + 4 * t))
            B, W, m = symbols("B W m")
            P = p.subs({n: B * m, e: -(m**2), t: W / m**6})
            J = q.subs({n: B * m, e: -(m**2), t: W / m**6}) / m**4
            eq(P, -1 - 4 * W - 12 * B * W**2 / m**9 + 4 * W**3 / m**18)
            eq(J, -5 * B**4 + 30 * B**2 - 10 - 20 * B * W / m**9)
            eq(diff(P, W), -4 - 24 * B * W / m**9 + 12 * W**2 / m**18)
        print(degree, "original scaled pair verified")
        var = f if degree == 56 else c
        shift = 1 if degree == 56 else 2
        D = X**12 + var * X ** (4 if degree == 56 else 6) + X**2 + e * X + t
        r = Poly(rem(X**degree, D, X), X)
        A = Matrix([r.nth(11), r.nth(7)])
        for sign in (1, -1):
            sub = {e: sign, t: -Q(1, 3 * shift), var: 0}
            assert A.subs(sub) == Matrix([0, 0])
            J = A.jacobian([t, var]).subs(sub)
            assert J == sign * (
                Matrix.diag(-4, -20) if degree == 56 else Matrix.diag(-6, 12)
            )
            print(
                degree,
                "eta",
                sign,
                "diagonal",
                J[0, 0],
                J[1, 1],
                "R10,R9",
                r.nth(10).subs(sub),
                r.nth(9).subs(sub),
            )
            assert r.nth(10).subs(sub) != 0 and r.nth(9).subs(sub) != 0


def omega_check():
    # Coefficients at H,D,L in independent reduced coordinates.
    d, e, u, v, w, j, q6, q5, q4, mu = symbols("d e u v w j q6 q5 q4 mu")
    H = {0: 1, 2: u, 3: v, 5: w}
    Lp = {0: 1, 2: d, 3: e, 4: j}
    D = mul(H, Lp)
    for z, a in [(6, q6), (7, q5), (8, q4), (9, e * q6 + d * q5 + mu)]:
        D[z] = get(D, z) + a
    N = mul(power(H, 5), power(Lp, 4))
    for i in [4, *range(6, 14)]:
        N[i] = symbols("N" + str(i))
    P = mul(Lp, N, power(D, -5, bound=7), bound=7)
    A = P[6] + d * P[4]
    B = P[7] + e * P[4]
    Om = get(mul(Lp, N, power(D, -4, bound=13), bound=13), 13)
    eq(diff(Om, q5), -4 * A)
    eq(diff(Om, q6), -4 * B)
    eq(diff(Om, q4))
    eq(diff(A, q5))
    eq(diff(A, q4))
    eq(diff(A, q6), -5)
    eq(diff(Om - Q(4, 5) * A * B, q5))
    eq(diff(Om - Q(4, 5) * A * B, q6))
    # The lower shift S, F's shift U, and two remainders M and B2.
    a, b, m = symbols("a b m")

    def body(c, extra):
        Y = {i: c * w for i, w in H.items()}
        for i in [4, 6, 7, 8]:
            Y[i] = symbols(extra + str(i))
        return Y

    S = body(1, "S")
    U = body(a, "U")

    def low(c, name):
        # Terms from Pi6 do not reach the two queried residues.
        Y = {i: c * w for i, w in power(H, 2).items()}
        for shift in [4, 6, 7, 8]:
            z = symbols(name + str(shift))
            for i, val in H.items():
                Y[i + shift] = get(Y, i + shift) + z * val
        return Y

    M = low(m, "M")
    BB = low(b, "B")
    h = w - u * e - v * d + 2 * d * e
    P1 = power(D, -1)
    P2 = power(D, -2)
    eq(get(mul(BB, P1), 5) + get(mul(U, S, P1), 5), h * (a + b))
    om = (
        get(mul(Lp, BB, P1), 9)
        + get(mul(Lp, U, S, P1), 9)
        + get(mul(Lp, U, BB, P2), 5)
        + get(mul(Lp, M, S, P2), 5)
    )
    eq(om, -mu * (a + b) + h * (a * b + m))
    n, theta, lam, delta, astar = symbols("n theta lam delta astar")
    b0 = theta - n - astar
    eq(
        (astar + b0) * n + lam + b0 * n - delta,
        -(2 * n**2 + (astar - 2 * theta) * n + delta - lam),
    )
    print("Omega, new pivot, (5) and (11) verified")


def product():
    a, b, c, r, s, _g, Q5, Q6, h, mu, p, q, M, l = symbols(
        "a b c r s g Q5 Q6 h mu p q M l"
    )
    i = (r - l * b - p * l * M + Q6 * (M + a * l)) / (M - a * l)
    j = (s - l * c - q * l * M + Q5 * (M + a * l)) / (M - a * l)
    f = b - a * i
    k = c - a * j
    for f1 in [
        a * i + f - b,
        a * j + k - c,
        l * f + i * M + p * l * M - Q6 * (M + a * l) - r,
        l * k + j * M + q * l * M - Q5 * (M + a * l) - s,
    ]:
        assert simplify(f1) == 0
    tail = (i * k + j * f - h * l * M - mu * (M + a * l)).subs({a: 0, b: 1, c: 1})
    assert (
        simplify(tail - (r + s) / M - Q6 - Q5 + mu * M + (2 / M + p + q + h * M) * l)
        == 0
    )
    P, W = symbols("P W")
    i = (P - l) / (M - a * l)
    j = (W - l) / (M - a * l)
    assert (
        simplify(
            (i + j - 2 * a * i * j) * (M - a * l) ** 2
            - ((P + W - 2 * l) * M - a * (2 * P * W - l * (P + W)))
        )
        == 0
    )
    print("simultaneous production and prescribed first mark verified")


if __name__ == "__main__":
    for k in (3, 4):
        derivative_tests(k)
        simultaneous_head(k)
    limits()
    product()
    omega_check()
    print("PASS")
