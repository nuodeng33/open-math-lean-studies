"""Guard for Gamma14. Generic weight bounds and one exact simultaneous witness."""

from math import comb

from flint import nmod_poly as Poly
from sympy import isprime

import four as f
import guard_jets as jets
from guard_jets import ctx


def weights(q, r, y, c, low=False):
    n = f.NEG
    D = (c, y, r, 0, 0, 0, 0, n, 0)
    L = (n, 0, 0, n, 0)
    T = [0, n]
    for i in range(2, 18):
        T.append(
            max(
                [D[8 - j] + T[i - j] for j in range(2, min(i, 8) + 1)]
                + ([2 * q + T[i - 8]] if i >= 8 else [])
            )
        )
    M = T[12::-1]
    times = f.times
    su = f.maximum
    at = f.get
    N = su(tuple(t + q for t in D), (n, T[15] - q, T[14] - q))
    P = su(M, N)
    DN = times(D, N)
    DL = times(D, L)
    Lq = tuple(v - q for v in L)
    P1 = su((0,), Lq)
    z0 = times(D, su(times(M, M), times(N, N)))
    z1 = times(D, su(M, times(N, Lq)))
    z2 = times(D, su((0,), times(Lq, Lq)))

    def row(i):
        return [
            (at(P, i),),
            *((at(P, i - j), at(P1, i - j)) for j in (1, 2, 4)),
            (DN[i], max(at(P, i), at(DL, i)) - q if i <= 8 and i != 7 else n),
            (0,) if low else (max(0, z0[i]), z1[i], z2[i]),
        ]

    def com(i, j):
        return [su(a, b) for a, b in zip(row(i), row(j), strict=True)]

    m = [row(i) for i in f.J5]

    def bound(R):
        return f.det_bounds(m + [R])

    a, b, g, h = [bound(z) for z in (com(5, 8), com(3, 8), row(14), com(3, 5))]
    A = f.det_bounds([R[:5] for R in m])[0]

    def res(u, v):
        return f.det_bounds([[(z,) for z in rr] for rr in f.sylvester(u, v, n)])[0]

    gg = [g[0], A, n]
    if low:
        return a, b, g, h
    return A, a, b, g, h, res(a, b) - 2 * A, res(gg, h) - 2 * A


p = f.p
Y = f.Y
X = f.XX
one = f.ONE


def read_h(x):
    D, L, _T, _, _ = f.high(x, 0, 0)
    return (D[3] - f.A * L[1] - x * L[2] + 2 * L[1] * L[2]) % p


xh = -read_h(0) * pow(read_h(1) - read_h(0), -1, p) % p


def point(q, r):
    f.r = r
    x = xh
    V = f.high(x, 0, 0, q=q)[3]
    U = (f.high(x, 1, 0, q=q)[3] - V) % p
    if not U:
        return None
    y = -V * pow(U, -1, p) % p
    g = f.high(x, y, 0, q=q)[4]
    s = (f.high(x, y, 1, q=q)[4] - g) % p
    if not s:
        return None
    c = -g * pow(s, -1, p) % p
    D, L, T, F, G = f.high(x, y, c, q=q)
    assert F == G == 0
    K = U**3 * s % p
    vals = [f.determinants(x, D, L, T, m, q) for m in (0, 1, -1, 2)]
    d = f.det(vals[0][0])
    if not d:
        return None

    def cubic(i, j):
        a, b, c, d = [z[1][i][j] for z in vals]
        v2 = ((b + c) * f.half - a) % p
        v3 = (d - a - 4 * v2 - b + c) * pow(6, -1, p) % p
        return [a, ((b - c) * f.half - v3) % p, v2, v3]

    def res(i):
        a, b = cubic(i, 0), cubic(i, 1)
        if i == 14:
            assert not a[3] and not a[2]
            a = a[:3]
        return (
            f.det(f.sylvester(a, b, 0))
            * pow(K, 13 if i == 8 else 9, p)
            * pow(d, -2, p)
            % p
        )

    return r, (U, V, U * s % p, K * d % p, res(8), res(14))


def grid():
    old = f.r
    xx = list(range(1, 52))
    tab = []
    for q in xx:
        xs, cols = zip(*(v for r in range(1, 87) if (v := point(q, r))))
        row = [f.fit(xs, col, n) for col, n in zip(zip(*cols), (1, 1, 2, 6, 78, 54))]
        tab.append(row)
    f.r = old
    U, V, S = tab[0][:3]
    assert all(row[:3] == [U, V, S] for row in tab)
    pol = []
    for j, n, upper in [(3, 6, 2), (4, 78, 17), (5, 54, 12)]:
        pol.append(
            [
                f.fit(
                    xx,
                    [int(v[j][i]) * pow(q, 28, p) % p for v, q in zip(tab, xx)],
                    upper + 28,
                )
                for i in range(n + 1)
            ]
        )
    return U, V, S, *pol


def translate(a, v):
    return [
        sum(w * comb(j, i) * pow(v, j - i, p) for j, w in enumerate(a) if j >= i)
        for i in range(len(a))
    ]


def initial(z, q, b):
    H = max((u.degree() - 28) * q + b * i for i, u in enumerate(z) if u)
    assert q
    w = Poly(
        [
            int(u[28 + (H - b * i) // q])
            if u and (u.degree() - 28) * q + b * i == H
            else 0
            for i, u in enumerate(z)
        ],
        p,
    )
    return H, w


def special(root, y):
    old = f.r
    f.r = root

    def high(y, c, q):
        return f.high(xh, y, c, q=q)

    _D, L, T, _, _ = high(0, 0, 0)
    k, l = L[2], L[1]
    a = high(0, 0, 1)[2]
    b = high(1, 0, 0)[2]
    c = high(0, 1, 0)[2]
    vals = dict(zip(["u", "v", "w", "b", "t", "h", "a"], T[12:5:-1]))
    vals.update(
        g=T[4],
        x=xh,
        A=f.A,
        d=f.d,
        r=root,
        k=k,
        l=l,
        j=T[4] - f.d - f.A * k,
        i=2 * (a[12] - T[12]),
        Y=y,
    )
    for i, key in [(14, "Z"), (15, "B")]:
        vals.update(
            {
                key + str(t + 1): v % p
                for t, v in enumerate(
                    (
                        T[i] - a[i],
                        T[i] - c[i],
                        T[i] - b[i] + (3 * pow(8, -1, p) if i == 14 else 0),
                        -T[i],
                    )
                )
            }
        )
    G2 = (high(0, 0, 1)[4] - high(0, 0, 0)[4]) % p
    f.r = old
    vals.update({s: 0 for s in ctx.names()[-9:]})
    return {k: v % p for k, v in vals.items()}, G2


def mv(z, vals):
    c = [0] * 5
    for t, w in z.to_dict().items():
        v = int(w.p) * pow(int(w.q), -1, p) % p
        for key, j in zip(ctx.names()[1:], t[1:]):
            if j:
                v = v * pow(vals[key], j, p) % p
        c[t[0]] = (c[t[0]] + v) % p
    return Poly(c, p)


def test_weights():
    # r -> infinity at fixed q: w(K) = 4, y bounded, c of weight at most 1.
    assert weights(0, 1, 0, 1)[0] + 4 == 6
    rows = {
        (1, 0): (2, 17, 12),
        (1, 1): (6, 69, 48),
        (3, 4): (23, 266, 185),
        (1, 2): (11, 136, 95),
        (1, -1): (0, -9, -6),
        (3, -4): (-1, -41, -31),
        (1, -2): (-1, -16, -13),
    }
    for (a, b), out in rows.items():
        K = 4 * b if b >= 0 else 2 * b
        data = a, max(b, 0), max(-b, 0), max(abs(b), 2 * a - abs(b))
        D, u, v, g, h, P, Q = weights(*data)
        for raw, low in zip((u, v, g, h), weights(*data, True), strict=True):
            assert all(z + 4 * a <= raw[i] for i, z in enumerate(low))
        if (a, b) == (3, -4):
            P = 3 * 27 + 3 * 26 - 9 * 9 - 1 - 2 * D
        assert (K + D, 13 * K + P, 9 * K + Q) == out
    # Bounds for a simple root of Sigma, using the shifted m.
    D = weights(1, 0, 0, 3)[0]
    assert (D - 1, 6 * 8 - 9 * 3 - 2 * D - 13, 3 * 6 + 2 * 8 - 6 * 3 - 2 * D - 9) == (
        1,
        4,
        3,
    )
    print("Universal bounds", rows)
    return rows


def faces(polys, center, a, b, expected):
    D, P, Q = (translate(z, center) for z in polys)
    init = [initial(z, a, b) for z in (D, P, Q)]
    assert tuple(row[0] for row in init) == expected
    return [row[1] for row in init]


def at_U(three, U, V, d, P, Q):
    u = int(U.roots()[0][0])
    beta = (4 * xh - Y[29]) * f.half % p
    gamma = (4 * f.A - Y[30]) * f.half % p
    C = 13 * pow(9, -1, p) % p
    y = -2 * C * gamma * pow(beta, -1, p) % p
    w = -int(V(u)) * pow(y * int(U[1]), -1, p) % p
    assert w == 623451 and d(w)
    quotient, rem = divmod(Q, (X - w) ** 3)
    assert not rem and quotient.degree() == 1 and quotient.gcd(P) == one
    vals, G2 = special(u, y)
    vals.update(C=C)
    assert G2
    jac = []
    pol = []
    for z, bd in zip(three, [13, 13, 9], strict=True):
        v = mv(z.co(bd), vals)
        pol.append(v)
        jac.append(
            [
                int(mv(z.co(bd).derivative(ctx.names().index("C")), vals)[0]),
                int(v[1]),
                int(mv(z.co(bd - 2), vals)[0]),
            ]
        )
    assert pol[0].degree() == 3 and pol[0].gcd(pol[1]) == X
    assert not pol[2]
    assert f.det(jac) == 561287
    print("U exceptional:", w, "Jacobian", jac, "det", f.det(jac))


def at_sigma(dd, U, V, S, root, P, Q):
    vals, G2 = special(root, -int(V(root)) * pow(int(U(root)), -1, p) % p)
    assert G2
    common = P.gcd(Q)
    assert common.degree() == 1 and common[0]
    den = int(common[0])
    C = G2 * int(U(root)) * pow(int(S.derivative()(root)) * den, -1, p) % p
    vals["C"] = C
    R = mv(dd[1].co(4), vals)
    d = mv(dd[-1].co(12), vals)
    assert R.degree() == 1 and d.degree() == 4 and R.resultant(d)
    print(
        "Sigma root", root, "common", common, "R", R, "D53", d, "result", R.resultant(d)
    )


def sharpness():
    """Exhibit bad ordered fibers at the fourth-power scale."""
    assert f.r == 3
    xs = list(range(1, 17))
    table = []
    for q in xs:
        V = f.high(xh, 0, 0, q=q)[3]
        U = (f.high(xh, 1, 0, q=q)[3] - V) % p
        y = -V * pow(U, -1, p) % p
        g = f.high(xh, y, 0, q=q)[4]
        sigma = (f.high(xh, y, 1, q=q)[4] - g) % p
        c = -g * pow(sigma, -1, p) % p
        D, L, T, F, G = f.high(xh, y, c, q=q)
        assert not F and not G
        base, pairs = f.determinants(xh, D, L, T, 0, q)
        a, b = pairs[8]
        row = [q * f.det(base) % p]
        for i in (16, 13):
            f.Y[i] += 1
            try:
                da, db = f.determinants(xh, D, L, T, 0, q)[1][8]
            finally:
                f.Y[i] -= 1
            row.extend([q**4 * (da - a) % p, q**4 * (db - b) % p])
        table.append(row)
    bounds = (3, 8, 8, 8, 8)
    delta, a, b, c, d = [
        int(f.fit(xs, col, k)[k])
        for col, k in zip(zip(*table, strict=True), bounds, strict=True)
    ]
    minor = (a * d - b * c) % p
    assert delta and minor
    print("Sharp fourth power: leading determinant and minor", delta, minor)


def main():
    assert isprime(p)
    jets.identities()
    dd, three = jets.check()
    rows = test_weights()
    sharpness()
    U, V, S, D, P, Q = grid()
    assert U.degree() == 1 and V.degree() == 1 and S.degree() == 2
    u = int(U.roots()[0][0])
    s = [int(w) for w, e in S.roots()]
    assert len(s) == 2 and S(u) and V(u)
    assert int(U[1]) == 3 * pow(4, -1, p) % p and not read_h(xh)
    assert xh and (xh + f.high(xh, 0, 0)[1][1]) % p
    print("x_h, r0, sigma roots", xh, u, s)
    # q Delta has q-degree at most 3. Its r-coefficients generate the unit ideal.
    D0, D1 = (v.right_shift(27) for v in D[:2])
    assert D0.degree() == D1.degree() == 3 and D0.gcd(D1) == one
    assert all(v == v.right_shift(27).left_shift(27) for v in D)
    polys = (D, P, Q)
    # Lower / upper endpoint indices of Q's faces.
    ends = {
        (1, -2): (0, 4),
        (3, -4): (4, 13),
        (1, -1): (13, 18),
        (1, 0): (18, 36),
        (1, 1): (36, 41),
        (3, 4): (41, 50),
        (1, 2): (50, 54),
    }
    for (a, b), out in rows.items():
        d, v, w = faces(polys, u, a, b, out)
        i, j = ends[a, b]
        assert w.degree() == j and w[i] and w == w.right_shift(i).left_shift(i)
        if not b:
            fac = translate([Poly([int(c)], p) for c in U**26 * S**13], u)
            fac = Poly([int(c[0]) for c in fac], p)
            assert v.degree() == 52 and not v % fac
        elif (a, b) == (1, -2):
            at_U(three, U, V, d, v, w)
        else:
            assert v.gcd(w.right_shift(i)) == one
        print((a, b), out, "Q ends", i, j)
    for root in s:
        _, v, w = faces(polys, root, 1, -1, (1, 4, 3))
        assert w.degree() == 9 and w[0]
        at_sigma(dd, U, V, S, root, v, w)
    print("All guard checks passed.")


if __name__ == "__main__":
    main()
