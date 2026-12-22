"""Exact algebra and real sign tests for TWO-MINORS-56.md (SymPy).
The checks use polynomial extraction at infinity and an indeterminate scale.
"""

import sympy as sp

if not __debug__:
    raise RuntimeError("enable assertions")
X = sp.Symbol("X")
E = sp.expand


def row(p, i):
    return E(p).coeff(X, i)


def quo(p, q):
    return sp.div(E(p), E(q), X)[0].expand()


def rem(p, q):
    return sp.div(E(p), E(q), X)[1].expand()


def root(N, k):
    n, r = divmod(int(sp.degree(N, X)), k)
    assert not r and row(N, n * k) == 1
    U = X**n
    for i in range(n - 1, -1, -1):
        j = n * (k - 1) + i
        U += (row(N, j) - row(U**k, j)) * X**i / k
    assert sp.degree(E(N - U**k), X) < n * (k - 1)
    return E(U)


def preprocess(N):
    T = root(N, 4)
    S = root(T, 2)
    A = E(T - S**2)
    W = root(N, 2)
    B = E(W - T**2)
    C = quo(N - W**2, 2 * T)
    return T, S, A, W, B, C


def test(sa, sb, al, ch, be, ps):
    Sa = X**7 + 2 * X**5 - 3 * X**4 - 2 * X**3 + X + 4
    Ta = E(Sa**2 + al * (X**6 + sa * X**5) + X**4 - 2 * X**3 + X**2 - 7 * X + 3)
    Ba = be * (X**13 + sb * X**12) + 5 * X**11 - 4 * X**10 + 2 * X**6 + X**2 + 4
    Ca = E(
        Sa * (ch * (X**6 + sa * X**5) + 4 * X**4 - X**3 + 3 * X - 8)
        + ps * (X**6 + sb * X**5)
        + sp.Rational(3, 4) * ch * al * X**5
        - X**3
        + X**2
        - 3
    )
    N = E((Ta**2 + Ba) ** 2 + 2 * Ta * Ca + 5 * X**13 - X**11 + 12 * X**7 - X**3 + 3)
    T, S, A, W, B, C = preprocess(N)
    assert (S, T, B, C) == (E(Sa), Ta, E(Ba), Ca)
    a, b, p, q, c, d = [
        row(A, 6),
        row(A, 5),
        row(B, 13),
        row(B, 12),
        row(C, 13),
        row(C, 12),
    ]
    h = rem(C, S)
    v = row(h, 6)
    w = row(h, 5) - 3 * c * a / 4
    assert a * d == b * c and p * w == q * v
    m = 2 * (q / p - b / a)
    r = m / a
    k = p / (2 * m)
    theta = -c / m
    xi = (3 * theta * a / 2 - v) / (2 * m)
    P = (3 * al * ch + 4 * (sb - sa) * ps) ** 2 + 16 * be * ch**2 * (sb - sa)
    assert E(P - 16 * m**4 * (xi**2 + k * theta**2)) == 0
    if P < 0:
        print("Strict negative sign in this construction only", P)
        return
    disc = sp.sqrt(xi**2 + k * theta**2)
    a1 = (xi - disc) / theta
    a2 = (xi + disc) / theta
    assert sp.simplify(a1 * a2 + k) == 0 and a1 != a2
    Z = S - 1 / (2 * r)
    M0 = S + r * A
    C0 = E(theta * (T - Z * M0) - xi * quo(Z * M0**2, T) - C)
    H = quo(C0, S)
    v = row(H, 0)
    U = E((H - v) / theta)
    assert sp.degree(U, X) <= 4
    M = E(M0 + U)
    low = E(Z**2 - T + M / r)
    assert sp.degree(low, X) <= 4
    h0 = E(B - k * (M**2 - T))
    assert sp.degree(h0, X) <= 11
    J0 = E(theta * T * M + xi * M**2 + v * T)
    D0 = E(N - (W + theta) ** 2 + 2 * Z * J0)
    assert sp.degree(D0, X) <= 18
    g = quo(-D0, 2 * Z)
    eta = E(D0 + 2 * Z * g)
    assert sp.degree(eta, X) <= 6
    s = sp.Symbol("s", positive=True)
    T1 = T + s**2 * eta
    H1 = E(T1**2 + k * (M**2 - T1) + h0 + theta)
    J1 = E(Z / s + s * (theta * T1 * M + xi * M**2 + v * T1 + g))
    for ai in (a1, a2):
        mu = -h0 - theta - 2 * ai * (Z / s**2 + g) / theta
        assert sp.degree(E(mu), X) <= 11
        P1 = E((T1 + ai * M) ** 2 - mu)
        assert E(P1 - H1 - k * T1 - 2 * ai * (J1 / s - v * T1) / theta) == 0
    target = E(H1**2 - J1**2 + (T1 - M / r + low) / s**2)
    assert sp.degree(target, X) == 56 and row(target, 55) == 0
    assert sp.Poly(E(target - N), s).nth(0) == 0
    assert sp.Poly(E(target - N), s).nth(1) == 0
    print(
        "Exact lift",
        (sa, sb, al, ch, be, ps),
        "k",
        k,
        "root separation square",
        4 * disc**2 / theta**2,
    )


if __name__ == "__main__":
    test(-2, 1, 2, 3, 5, -1)
    test(2, 1, 1, -1, 1, 4)
    test(2, 1, 1, 4, 1, 3)
    print("PASS")
