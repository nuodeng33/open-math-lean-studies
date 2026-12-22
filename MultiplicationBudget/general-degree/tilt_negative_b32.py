"""Stable selection at b<0 and w=x=y=z=0. Run beside square_signed32_check.py."""

import sympy as s

from square_signed32_check import H, Q, g, j, leads, pol, real_cut, solve, system


def items(M):
    K, solved = solve(M)
    assert [t[1] for t in solved] == [K * pol(H) ** k for k in (5, 4, 3)]
    b, a, n = [q[0][:3] for q in solved]
    X, Y = [[pol(s.cancel(M[k, i] * H**4)) for i in (0, 1, 2, 3, 4)] for k in (0, 2)]
    h = pol(H)
    r0 = pol(j * (4 * j * j + 3))
    v0 = pol(6 * j * j + Q(3, 2)) * h * h - r0 * r0
    c = [X[1] * Y[i] - Y[1] * X[i] for i in (2, 3, 4)]
    d = [X[i] * Y[0] - X[0] * Y[i] for i in (2, 3, 4)]
    w = [r0 * (r0 * h * h * G + v0 * C) for C, G in zip(c, d)]

    def pt(P):
        u, B, C = P

        def ev(x):
            return u * x[0] + B * x[1] + C * x[2]

        T = Q(3, 2) * K * u + 12 * ev(d)
        L = -pol(j) * T - 2 * ev(c) - K * B * Q(1, 2)
        N = ev(n)
        G1 = 2 * ev(w) * T + h * N * L
        G2 = h * h * (G1 + h * N * L) + N * N
        return ev(c), ev(w), ev(a), N, G1, G2

    p = pt([b[1], -b[0], 0])
    q = pt([b[2], 0, -b[0]])
    z = pt([b[1] + b[2], -b[0], -b[0]])
    return K, b, p, q, [z[i] - p[i] - q[i] for i in (4, 5)]


def small(P, K):
    p = P
    assert not p.is_zero
    while True:
        d = p.gcd(K)
        if d.degree_list() == (0, 0):
            break
        p = p.exquo(d)
    return p


limit = Q(13, 100)


def cert(F, K, P, upper):
    p = small(P, K * pol(H * j))
    lin, R = F.subresultants(p)[-2:]
    assert lin.degree(g) == 1
    a, b = [s.Poly(lin.as_expr().coeff(g, i), j) for i in (1, 0)]
    R = s.Poly(R.as_expr(), j, domain="QQ")
    assert R == F.resultant(p)
    n = 0
    for (l, r), m in R.intervals(eps=Q(1, 10**45), inf=0, sup=upper):
        if r <= 0:
            continue
        assert 0 < l < r < upper and m == 1

        def sg(piece, lo=l, hi=r):
            vals = [(c * lo**i, c * hi**i) for (i,), c in piece.terms()]
            if sum(min(t) for t in vals) > 0:
                return 1
            assert sum(max(t) for t in vals) < 0
            return -1

        assert sg(a) * sg(b) < 0
        n += 1
    print(
        "up to",
        upper,
        "degree",
        R.degree(),
        "excluded positive-g candidates",
        n,
        flush=True,
    )


def run():
    F, M = system()
    K, b, p, q, z = items(M)
    real_cut(F, K, [(128, -1), (248, -1), (266, -1)])
    real_cut(F, b[0], [(122, -1), (133, 1), (249, -1), (255, -1), (566, -1)])
    for t in b[1:]:
        cert(F, K, t, Q(7, 50))
    for t in [p[0], q[0], p[1], q[1], *p[4:], *q[4:], *z]:
        cert(F, K, t, limit)
    fg = F.eval(j, limit).set_domain("QQ")
    iv = [(x, y) for (x, y), k in fg.intervals(eps=Q(1, 10**150)) if -1 < x < y < 0]
    assert len(iv) == 1
    lo, hi = iv[0]

    def sign(x):
        t = x.eval(j, limit).set_domain("QQ") % fg
        assert not t.is_zero and t.count_roots(lo, hi) == 0
        return int(s.sign(t(lo)))

    assert sign(K) == sign(pol(H)) == -1
    assert list(map(sign, b)) == [1, -1, -1]
    for e in [p, q]:
        assert list(map(sign, e)) == [1, 1, 1, -1, -1, -1]
    assert list(map(sign, z)) == [-1, -1]
    print("Right endpoint, segment coefficients and both guards verified")
    B, A, N = leads(F, K, solve(M)[1], 0)
    assert [s.cancel(v / j).subs(j, 0) for v in B[:3]] == [Q(3, 16), 0, -Q(1, 4)]
    assert [s.sympify(v).subs(j, 0) for v in A[:3]] == [0, -Q(3, 16), 0]
    assert [s.sympify(v).subs(j, 0) for v in N[:3]] == [0, Q(3, 2), 0]
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    run()
