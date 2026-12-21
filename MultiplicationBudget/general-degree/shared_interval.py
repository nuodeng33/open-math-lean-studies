"""Arithmetic checks for the common projections of a 32/44/56 triple."""

from sympy import Matrix, Poly, Symbol, cancel, expand, symbols
from sympy import Rational as Q

from high_pair_44 import Head, canonical, neg
from pencil_44 import X, poly


def realize_head(Y, u, v, a0, A, B, r):
    L, h, z, eta, xi = canonical(Y, u, v)
    d, e = L.nth(2), L.nth(1)
    lam = eta + r / 4
    Z = Head(
        Y,
        u,
        v,
        z.nth(4) - lam,
        z.nth(6) + (d - u) * lam + A / 4,
        z.nth(7) + (e - v) * lam + B / 4,
        (4 * lam + 2 * r - a0) / 3,
    )
    assert Z.p == A and Z.q == B and Z.R[1] == r
    assert Z.j == h * (xi + a0 * a0 / 3 - 3 * r * r / 8) + 3 * A * B / 4
    return Z


def log3(q):
    d = q.degree()
    assert q.nth(d) == 1 and q.nth(d - 1) == 0
    a, b = q.nth(d - 2), q.nth(d - 3)
    return Matrix([a, b, q.nth(d - 5) - a * b])


def check_pair(Z, L, H):
    T = H * L
    h = neg(H, L)
    theta = neg(Z, T**2) / h
    M = neg(Z, T * H) / h
    return theta, M


def upper(N, Y, head):
    H, T = head.H, head.T
    U = N.quo(Y)
    K = U - T - H.mul_ground((U - T).nth(8))
    return Matrix([K.nth(i) for i in (6, 5, 3)])


def mark_limits(head, t, x2, x3, s1, s2):
    # The two octic coordinates are known rational numbers on the conic.
    marks, _, _, _ = head.secant(s1, s2)
    (l0, A0), (l1, A1) = marks
    assert A0 > 0 and A1 > 0
    base = head.ghead + head.T.mul_ground(t)
    code = head.split(head.Y.quo(base))
    Xs = [x2, x3]

    # n6 = m0 + m2 y2 + m3 y3 by the seventh-row solve.
    def n6(y, z):
        G = (
            base
            + head.six[1].mul_ground(x2)
            + head.six[2].mul_ground(x3)
            + head.six[3].mul_ground(y)
            + head.six[4].mul_ground(z)
        )
        return head.split(head.Y.quo(G))[-1]

    z0 = n6(0, 0)
    c2 = n6(1, 0) - z0
    c3 = n6(0, 1) - z0
    assert n6(2, -5) == z0 + 2 * c2 - 5 * c3
    N = Symbol("N")
    z = Symbol("z")
    Bs = [N, -N + z]
    den = l1 - l0 + Bs[1] / A1 - Bs[0] / A0
    Ynum = []
    corr = [[], []]
    Ds = [[], []]
    bs = [code[2] + l * head.R[1] for l, _ in marks]
    for j, x in enumerate(Xs):
        pj = code[3 + j]
        rj = head.R[2 + j]
        mj = code[6 + j]
        uv = head.UV[j]
        h = []
        cs = []
        for i, (ell, a) in enumerate(marks):
            dj = pj + ell * rj - x
            Ds[i].append(dj)
            ci = (
                (head.a + ell) * (pj + ell * rj)
                - 2 * mj
                + (2 * head.c - head.a - 3 * ell) * x
            ) / a
            cs.append(ci)
            h.append(
                (2 * bs[i] * dj - uv * bs[i] ** 2 - 2 * Bs[i] * ci + uv * Bs[i] ** 2)
                / 4
            )
        y = expand(h[1] - h[0])
        assert Poly(y, N).degree() <= 1
        Ynum.append(y)
        for i, (_, a) in enumerate(marks):
            corr[i].append(expand(cs[i] * den + 2 * y / a))
    n6num = expand(z0 * den + c2 * Ynum[0] + c3 * Ynum[1])
    test = []
    for i, (ell, _) in enumerate(marks):
        test.append(
            expand(
                (2 * Ds[i][0] * Ds[i][1] - head.h * bs[i] ** 2 + head.h * Bs[i] ** 2)
                * den**2
                - 2 * corr[i][0] * corr[i][1]
                - 4 * ell * den * n6num
            )
        )
    f = expand(test[1] - test[0])
    assert Poly(f, z).degree() <= 4
    assert expand(f.coeff(N, 3) + 2 * head.h * z * (1 / A0 + 1 / A1) ** 2) == 0
    assert Poly(f, N).degree() == 3
    # Certify an ordinary real root for an actual finite separation.
    m = 1
    while True:
        fm = Poly(f.subs(N, m), z)
        dm = Poly(den.subs(N, m), z)
        if fm.eval(-1) * fm.eval(1) < 0 and dm.eval(-1) * dm.eval(1) > 0:
            break
        m *= 2
    assert fm.count_roots(-1, 1) >= 1
    print(
        "cleared equation in last difference: degree",
        fm.degree(),
        "strict sign bracket and no pole at N =",
        m,
    )


def check(Y):
    u, v = Q(5), Q(7)
    a0, A, B, r = map(Q, [3, 2, -5, 7])
    head = realize_head(Y, u, v, a0, A, B, r)
    # Get one actual pair of products with known factor witnesses.
    s1, s2 = Q(1), Q(2)
    marks, _, _, _ = head.secant(s1, s2)
    l = marks[0][0]
    get, pars = head.section(3, s1, s2, ratios=(Q(2), Q(7)))
    x2 = Q(11)
    x3 = -(pars[0] * x2 + pars[3]) / (pars[1] + pars[2] * x2)
    F, G, E = get(x2)
    Y1 = Y - E
    assert E.degree() <= 17
    H, L, T = head.H, head.L, head.T
    # Build six and eight with the very same prefix.
    J = H + poly(7 * X**4 + 5 * X**2 + 4 * X + 2)
    K = T + H.mul_ground(-5) + poly(4 * X**4 + 3 * X**2 + 2 * X - 11)
    Z = (F + G.mul_ground(l) + T.mul_ground(13)) * J + H
    N = Y1 * K + F * G + T
    K += poly(1)
    assert (N - K * Y).degree() <= 36
    assert log3(L) == 3 * log3(Y) - 4 * log3(Z)
    assert log3(H) == 3 * log3(Z) - 2 * log3(Y)
    assert log3(N) == 2 * log3(Y) - log3(Z)
    theta, M = check_pair(Z, L, H)
    assert (theta, M) == (head.a + l, head.m1 + l * head.n1)
    assert theta**2 - 4 * M == marks[0][1] ** 2
    # Decode x2,x3 without the outputs of the final gates.
    base = head.ghead + T.mul_ground(3)
    P = Y.quo(base) + base.mul_ground(l)
    D, rem = Z.div(P)
    assert D == J and rem.nth(23) == 0
    assert rem.nth(22) == -x2 and rem.nth(21) == -x3
    P -= T * poly(x2 * X**2 + x3 * X)
    rem = Z - P * D
    assert (rem - (T * D).mul_ground(rem.nth(20))).degree() <= 18
    # Test the four head parameters by independent changes.
    ref = realize_head(Y, u, v, Q(0), Q(0), Q(0), Q(0))
    for da, db, dr, da0 in [(0, 0, 1, 0), (3, -7, 6, 9), (0, 0, 0, 2)]:
        alt = realize_head(Y, u, v, a0 + da0, A + da, B + db, r + dr)
        change = upper(N, Y, alt)
        assert (
            change == -Matrix([da, db, L.nth(1) * da + L.nth(2) * db + head.h * dr]) / 4
        )
        assert check_pair(Z, L, alt.H)[0] == theta
    values = [
        check_pair(Z, L, realize_head(Y, u, v, a0, A, B, r + i).H)[1] for i in range(3)
    ]
    assert values[2] - 2 * values[1] + values[0] == -Q(3, 8)
    # Recover the lower/upper sign interval using only Y, L and the locked head.
    _, h, _, eta, xi = canonical(Y, u, v)
    tau = 4 * eta
    lower = (
        xi
        - 3 * r**2 / 8
        + 3 * A * B / (4 * h)
        + theta * tau / 3
        - tau**2 / 9
        - (2 * tau - 3 * theta) ** 2 / 72
    )
    assert M - lower == Q(2, 9) * (a0 + (2 * tau - 3 * theta) / 4) ** 2
    assert lower < M < theta**2 / 4 and upper(N, Y, ref) != Matrix.zeros(3, 1)
    pos = abs(head.delta) + 3
    mark_limits(head, 3, x2, x3, pos, pos + 1)
    print(
        "same P,G and prefix: residues, triangular solves, interval and row-47 recovery checked"
    )


def check_secant():
    a, w, s, h0, h1, h2 = symbols("a w s h0 h1 h2")
    d = 2 * (w - a * s) / (s**2 - 1)
    a2 = a + s * d
    assert cancel(a2**2 - a**2 - 2 * w * d - d**2) == 0
    eq = h0 * (a + a2) + d * (h1 + d * h2)
    p = (h0 * (w * s - a) + (w - a * s) * h1) * (s**2 - 1) + 2 * h2 * (w - a * s) ** 2
    assert cancel(eq * (s**2 - 1) ** 2 - 2 * p) == 0
    assert (
        cancel(
            (eq.diff(s) - 2 * p.diff(s) / (s**2 - 1) ** 2) * (s**2 - 1) ** 3 + 8 * s * p
        )
        == 0
    )
    # Simple real roots for a nonsplit conic and a split-sign conic.
    for data in [(3, 2, -1, 4, 3), (2, 3, 2, -1, -1)]:
        vals = dict(zip((a, w, h0, h1, h2), data, strict=True))
        cubic = Poly(p.subs(vals), s)
        bad = (s**2 - 1) * (w - a * s) * ((s**2 - 1) * a2) * ((s**2 - 1) * (a + a2))
        assert cubic.degree() == 3 and cubic.discriminant() != 0
        assert cubic.gcd(Poly(cancel(bad).subs(vals), s)).degree() == 0
        assert cubic.count_roots() >= 1
    print("secant constraint, projected derivative and excluded roots checked")


if __name__ == "__main__":
    check_secant()
    check(poly(X**44))
    check(poly(X**44 + sum((i % 5 - 3) * X**i for i in range(43))))
