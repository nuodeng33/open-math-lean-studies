"""Signed selection for (l^4+D)^2 in the six-product A chart. Use python -B."""

import sympy as s

from negative_a32_check import W, a, be, controls, d, f, g, j, tau

H = 2 * g - 2 * j**2 - 1
r = j * (4 * j**2 + 3) / H
v = (6 * j**2 + s.S(3) / 2 - r**2) / H
Q = s.Rational


def pol(x):
    return s.Poly(x, g, j, domain="QQ")


def system():
    # Re-use the bivariate nilpotent reduction at rho=0, not a slot array.
    E, F, M = controls()
    u, l, p = s.symbols("u l rho")
    S = l**4 + u**3 * (3 * l**2 / 2 + be * l + s.Symbol("c")) + p
    P2 = j + f * u + d * u**2
    P1 = (
        (f * u + d * u**2) ** 2
        + s.S(3) / 2 * u**3
        + 2 * j * (f * u + d * u**2)
        + a * u**2
        + W * u
    )
    P = l**3 + P2 * l**2 + P1 * l + s.Symbol("p0") * u**3
    T = l**2 + 2 * P2 * l + P2**2 + 2 * P1 - s.S(3) / 2 * u**3
    Z = l**2 + 2 * (f * u + d * u**2) * l + (s.S(3) / 2 + 6 * f * d) * u**3

    def cut(expr):
        return s.rem(expr.expand(), u**4, u)

    assert s.degree(cut(P**2 - S * T), l) < 4
    assert (
        cut(
            T
            - Z
            - 2 * j * l
            - j**2
            - 2 * W * u
            - (3 * f**2 + 2 * a) * u**2
            - 6 * j * (f * u + d * u**2)
        )
        == 0
    )
    assert s.expand(2 * W * E[9] - E[7] * (E[8] - p) - E[4] - p * E[7]) == 0
    assert s.expand(E[8] - g**2 + (2 * j**2 + 1) * g + j**2 / 2 - Q(1, 8)) == 0
    N = s.Matrix(
        [[-2 - 4 * v, -12 * j - 8 * r, -3 * j / 2, -Q(1, 2), 0, -Q(1, 2), 0, 0, 0]]
    )
    lhs = E[7].subs({W: r * f, a: r * d + v * f**2})
    assert s.cancel(lhs - (N * s.Matrix([f**3, f * d, 1, be, 0, tau, 0, 0, 0]))[0]) == 0
    return pol(F), M.col_join(N)


def solve(M):
    # After clearing, eliminate the C,G columns by row combinations.
    hs = [4, 4, 4, 5, 3]
    rows = [
        [pol(s.cancel(x * H**k)) for x in row]
        for row, k in zip(M.tolist(), hs, strict=True)
    ]
    R, T = rows[0], rows[2]

    def pair(x, y):
        return x[0] * y[1] - x[1] * y[0]

    K = pair(R, T)
    data = []
    for i in (3, 1, 4):
        X = rows[i]
        U, V = pair(X, T), pair(R, X)
        L = [K * w - U * u - V * v for w, u, v in zip(X, R, T, strict=True)]
        assert L[0].is_zero and L[1].is_zero
        data.append((L[2:], K * pol(H ** hs[i])))
    return K, data


def real_cut(F, P, expected):
    P = P.exquo(P.gcd(pol(H**20 * j**2)))
    L, R = F.subresultants(P)[-2:]
    assert L.degree(g) == 1 and R.degree(g) == 0
    a0, b0 = [s.Poly(L.as_expr().coeff(g, k), j) for k in [1, 0]]
    R = s.Poly(R.as_expr(), j, domain="QQ")
    assert R == F.resultant(P)
    found = []
    for (x, y), order in R.intervals(eps=Q(1, 10**6)):
        if y <= 0:
            continue
        assert x > 0 and order == 1
        assert a0.count_roots(x, y) == b0.count_roots(x, y) == 0
        found.append((int(1000 * x), int(s.sign(a0(x) * b0(x)))))
        assert int(1000 * x) == int(1000 * y) and x * 1000 > int(1000 * x)
    print("degree", R.degree(), "positive roots (floor(1000j), sign of -g)", found)
    assert found == expected


def leads(F, K, rows, end):
    # Every Laurent numerator has a single parity. The first two jets suffice.
    sig, root = (1, 0) if end == 0 else (-1, -1)

    def jet(A):
        u = min(sig * j0 for (g0, j0), b in A.terms())
        buckets = [0, 0]
        for (g0, j0), b in A.terms():
            n = sig * j0 - u
            assert n % 2 == 0
            if n <= 2:
                buckets[n // 2] += b * g**g0
        return u, [s.sympify(z) for z in buckets]

    _, (p, q) = jet(F)
    assert p.subs(g, root) == 0 and p.diff(g).subs(g, root) != 0
    delta = -q.subs(g, root) / p.diff(g).subs(g, root)
    assert delta == (-2 if end == 0 else Q(5, 4))

    def first(A):
        h, (a0, a2) = jet(A)
        x = a0.subs(g, root)
        if x:
            return h, x
        x = (a2 + delta * a0.diff(g)).subs(g, root)
        assert x
        return h + 2, x

    def lt(A, B):
        if A.is_zero:
            return 0
        k, u = first(A)
        m, v = first(B)
        return u / v * j ** (sig * (k - m))

    assert lt(K, pol(H**8)) == (-Q(3, 2) if end == 0 else -4 * j * j)
    table = [[lt(a, b) for a in row] for row, b in rows]
    print("end", end, "B,A,N")
    for row in table:
        print(row)
    return table


def ends(table0, table1):
    b, c, w, x, y, z, D, t, J = s.symbols("b c w x y z D t J")

    def polys(tab):
        return tuple(
            sum(
                a * h * t**k
                for k, (a, h) in enumerate(zip(row, [1, b, c, w, x, y, z], strict=True))
            )
            for row in tab
        )

    B, A, N = polys(table0)
    assert (
        s.expand(
            (B / j).cancel().subs(j, 0)
            - (Q(3, 16) - c * t**2 / 4 - x * t**4 / 2 - 3 * z * t**6)
        )
        == 0
    )
    assert (
        s.expand(
            (A + D * t**4 * N).subs(j, 0)
            - t * (1 - 8 * D * t**4) * (-3 * b / 16 + w * t**2 / 16 - y * t**4)
        )
        == 0
    )
    B, A, N = polys(table1)

    def leading(h, k, degree, expected):
        # Single leading terms per column. A cancellation loses at least two j powers.
        p = s.expand(h.subs({t: t * J**k, j: J**2}, simultaneous=True))
        assert max(v.as_powers_dict()[J] for v in s.Add.make_args(p)) <= degree
        assert s.expand(p.coeff(J, degree) - expected) == 0

    leading(B, -2, 6, 4 * b * t - 12)
    leading(A + D * t**4 * N, -2, 6, Q(45, 2) - 9 * b * t)
    leading(B, 1, 9, 4 * t * (b - y * t**4))
    leading(A, 1, 9, -9 * t * (b - y * t**4))
    leading(N, 1, 5, -2 * t * (b - y * t**4))
    leading(A + Q(9, 4) * B, 1, 8, Q(9, 2) * t**2 * (c - z * t**4))
    leading(N + B / (2 * j**2), 1, 4, t**2 * (c - z * t**4))
    leading(B, 2, 14, -2 * t**5 * (2 * y + z * t))
    leading(A, 2, 14, 9 * y * t**5)
    leading(N, 2, 10, 2 * y * t**5)
    print(
        "Both ends, small / middle / large roots and the middle cancellations verified"
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    F, M = system()
    K, data = solve(M)
    print("K, B(0), A(0)")
    real_cut(F, K, [(128, -1), (248, -1), (266, -1)])
    real_cut(F, data[0][0][0], [(122, -1), (133, 1), (249, -1), (255, -1), (566, -1)])
    real_cut(F, data[1][0][0], [(64, -1), (128, 1), (177, -1), (249, -1), (267, -1)])
    ends(*(leads(F, K, data, k) for k in (0, 1)))
    print("PASS")
