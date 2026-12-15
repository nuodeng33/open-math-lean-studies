"""Fixed-K slices for the W and reciprocal-g corrections. Python 3, python-flint 0.9."""

from flint import arb, ctx, fmpq_mpoly_ctx
from flint import fmpq as Q
from flint import fmpq_poly as Poly

c = fmpq_mpoly_ctx.get(("g", "l", "b", "a", "t"))
g, l, b, a, t = c.gens()  # l is lambda = ell/K
zero, one = c.constant(0), c.constant(1)


def mul(f, h):
    out = [0] * (len(f) + len(h) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(h):
            out[i + j] += x * y
    return out


def div(f, h):
    assert h[-1] == 1
    f = list(f)
    d = len(h) - 1
    out = [0] * max(0, len(f) - d)
    for i in reversed(range(len(out))):
        out[i] = f[i + d]
        for j, x in enumerate(h):
            f[i + j] -= x * out[i]
    return out, f[:d]


def res(f, h):
    return div(f, h)[1][-1]


def coeff(h, i, j):
    return c.from_dict({(*m[:i], 0, *m[i + 1 :]): x for m, x in h.terms() if m[i] == j})


def build(k, S, R):
    """At u=w=0 recover E0..3, h and the elementary coefficients."""
    if k is not t:
        k = Q(k)
    e = [zero, b, a, zero, one]
    p, q = S[14] - 4 * a, S[13] - 4 * b
    e2 = mul(e, e)
    T, B = res(S, mul(e, e2)), res(S, e2)
    M, A = res(S, e), res(mul(e, R), S)
    L = k * T * l - (k * B + R[15]) / 2
    D, Z = div(S, e)[0], div(S, e2)[0]
    for i in [4, 2, 1, 0]:
        Z[i] = D[i] = zero
    F = [k * x for x in D]
    for i, x in enumerate(Z):
        F[i] -= k * l * x
    F[3] += L
    U, r = div(mul(F, F), S)
    n = [k * x for x in F]
    n[4] += g
    for i, v in [(1, b), (2, a)]:
        n[i] += v * g + k**3 * (S[12 + i] - 4 * v) / 8 - (r[12 + i] + k * R[12 + i]) / 2
    m = [x / 2 for x in U]
    m[0] += g - k**3 / 8
    sm, mm, nn = mul(S, m), mul(m, m), mul(n, n)

    def row(i):
        return (
            k**3 * (R[i] if i < len(R) else 0)
            - 2 * k * k * sm[i]
            - k * (mm[i] if i < len(mm) else 0)
            + nn[i]
        )

    assert not any(row(i) for i in range(13, 25))

    def pi(i):
        return row(i) - D[i] * row(12)

    if k is t:
        return q * pi(10) - p * pi(9), pi(7) - 2 * b * pi(10) - 2 * a * pi(9)
    E = [
        row(11) / k**2,
        pi(10) / k,
        pi(9) / k,
        (pi(7) - 2 * b * pi(10) - 2 * a * pi(9)) / k,
    ]
    h = pi(8) + l * row(12)
    assert E[3].derivative(0) == 2 * L
    assert h.derivative(0).derivative(0) == 2
    F0, F1, F2, Y = [v.subs({0: 0}) for v in E]
    D0 = 2 * L / k
    FF = F0 / k**2 + l * D0
    C = (q * F1 - p * F2) / k**3
    assert FF == T * (l * l - k / 4) - M + A / k
    W = [F0 / k, F1 / k**2, F2 / k**2 + (a - S[14]) * F0 / k]
    assert all(
        f.derivative(j + 1) == h0.derivative(i + 1)
        for i, f in enumerate(W)
        for j, h0 in enumerate(W)
    )
    return W, [FF, D0, C], L, h, Y, T, B, M, A


def uni(f):
    assert all(e[i] == 0 for e, v in f.terms() for i in (0, 1, 2, 4))
    d = {e[3]: v for e, v in f.terms()}
    return Poly([d.get(i, 0) for i in range(max(d, default=-1) + 1)])


s0 = [-1, 1, 1, -1, -3, -1, -1, 8, 3, 1, -3, -3, -1, -3, -1, 0, 1]
r0 = [0, 0, 0, 3, 3, -3, 2, -3, -2, -1, 3, -2, -2, -3, 1, -3]


def linpair(f, h, i):
    if f.degrees()[i] < h.degrees()[i]:
        f, h = h, f
    while h.degrees()[i] > 1:
        n = h.degrees()[i]
        while f.degrees()[i] >= n:
            m = f.degrees()[i]
            f = coeff(h, i, n) * f - coeff(f, i, m) * c.gens()[i] ** (m - n) * h
        d = zero
        for j in range(f.degrees()[i] + 1):
            d = d.gcd(coeff(f, i, j))
        f = f // d
        f = f / f.leading_coefficient()
        f, h = h, f
    assert h.degrees()[i] == 1
    return -coeff(h, i, 0), coeff(h, i, 1)


def power_table(x, n, P):
    tab = [Poly([1])]
    for _ in range(n):
        tab.append(tab[-1] * x % P)
    return tab


def cleared(f, x, indices, P, bmin=0):
    """Evaluate over QQ[a]/P with denominators cleared."""
    n = [max(bmin, f.degrees()[i]) for i in indices]
    tab = []
    for (s, t), k in zip(x, n):
        v = power_table(s, k, P)
        w = power_table(t, k, P)
        tab.append([v[j] * w[k - j] % P for j in range(k + 1)])
    groups = {}
    for m, d in f.terms():
        assert all(not v or i in (*indices, 3) for i, v in enumerate(m))
        k = tuple(m[i] for i in indices)
        groups[k] = groups.get(k, Poly([])) + Poly([d]).left_shift(m[3])
    value = Poly([])
    for k, v in groups.items():
        for j, ex in enumerate(k):
            v = v * tab[j][ex] % P
        value += v
    return value % P


def lift(rows, T):
    W = T is None
    f, h, r = rows
    U, V = f.resultant(h, 1), f.resultant(r, 1)
    if not W:
        U = U // T
    R = uni(U.resultant(V, 2))
    if W:
        P = R.gcd(uni(U.resultant(f.resultant(h + r, 1), 2)))
    else:
        P = R // R.gcd(R.derivative())
        P = P // P.gcd(R.derivative())
    assert P.degree() == (108 if W else 60) and (P.gcd(P.derivative())).degree() == 0
    nb, db = [uni(z) for z in linpair(U, V, 2)]
    assert db.gcd(P).degree() == 0
    la = linpair(h, f, 1)
    nl, dl = [
        cleared(z, [(nb, db)], (2,), P, max(x.degrees()[2] for x in la)) for z in la
    ]
    assert dl.gcd(P).degree() == 0
    for z in rows:
        assert not cleared(z, [(nl, dl), (nb, db)], (1, 2), P)
    return P, *la, nb, db


def roots(P):
    assert P.gcd(P.derivative()).degree() == 0
    rs = P.complex_roots()
    assert len(rs) == P.degree() and all(m == 1 for z, m in rs)
    for z, m in rs:
        assert z.imag == 0 or not z.imag.contains(0)
        if z.imag == 0:
            yield z.real


def value(p, x):
    v = arb(0)
    for a0 in reversed(p.coeffs()):
        v = v * x + a0
    return v


def sg(v):
    if v > 0:
        return 1
    assert v < 0, v
    return -1


def point(rows, P, nl, dl, nb, db):
    rs = P.complex_roots()
    assert len(rs) == P.degree() and all(m == 1 for z, m in rs)
    for x, m in rs:
        real = x.imag == 0
        if real:
            x = x.real
        else:
            assert not x.imag.contains(0)
        y = value(nb, x) / value(db, x)
        X = [arb(0), arb(0), y, x, arb(0)]
        z = evaluate(nl, X) / evaluate(dl, X)
        X[1] = z
        assert not jac(rows, X).contains(0)
        if real:
            yield X


def evaluate(h, X):
    v = arb(0)
    for m, d in h.terms():
        u = arb(d)
        for j, i in enumerate(m):
            if i:
                u *= X[j] ** i
        v += u
    return v


def jac(rows, X):
    (A, B, C), (D, E, F), (G, H, I) = (
        [evaluate(r.derivative(j), X) for j in (1, 2, 3)] for r in rows
    )
    return A * (E * I - F * H) - B * (D * I - F * G) + C * (D * H - E * G)


def interior(k, S, R):
    W, G, L, h, Y, T, _B, _M, _A = build(k, S, R)
    zs = list(point(W, *lift(W, None)))
    xi = s1 = s0 = 0
    for X in zs:
        d = sg(jac(W, X))
        ell = evaluate(L, X)
        X[0] = -evaluate(Y, X) / (2 * ell)
        if sg(evaluate(h, X)) < 0:
            xi += d * sg(ell)
    ys = list(point(G, *lift([G[1], G[0], G[2]], T)))
    for X in ys:
        d = sg(jac(G, X))
        s1 += d * sg(evaluate(Y, X))
        s0 += d * sg(evaluate(Y, X)) * sg(evaluate(T, X))
    assert s1 % 2 == s0 % 2 == 0
    print("W,G real", len(zs), len(ys), "xi,s0,s1", xi, s0 // 2, s1 // 2)
    return xi, s0 // 2, s1 // 2


def exterior(k, S, R):
    """The fixed ends of the reciprocal-g curve above k."""
    _W, _G, _L, _h, _Y, _T, B, M, A = build(1, S, R)
    C, F3 = build(t, S, R)
    x, y, z, tau = S[14], S[13], S[11], R[15]
    H = x * y - Q(4, 3) * z
    p = Poly([0, 1])

    def on_cut(f, d):
        v = Poly([])
        for m, w in f.terms():
            assert m[0] == m[1] == m[4] == 0
            i, j = m[2:4]
            assert d >= i
            v += w * (y * p - H) ** i * (x - p) ** j * p ** (d - i) / 4 ** (i + j)
        return v

    Bs = on_cut(B, 3)
    Bs1 = p * Bs.derivative() - 3 * Bs
    N = on_cut(A * B + tau * M, 4)
    assert (Bs.degree(), Bs1.degree(), N.degree()) == (6, 6, 9)
    n = len(list(roots(Bs)))
    s0, s1 = 1, (n - 2) * sg(H)
    for u in roots(Bs1):
        den = value(Bs, u) / u**3
        if sg(-tau / den - k) > 0:
            d = sg(H * value(Bs1.derivative(), u))
            s1 += d * sg(den)
            s0 -= d * sg(value(N, u))
    for u in roots(N):
        den = value(Bs, u) / u**3
        K = -tau / den
        if sg(K - k) < 0:
            continue
        X = [arb(0), arb(0), (y - H / u) / 4, (x - u) / 4, K]
        c0, c1, c2 = [evaluate(coeff(C, 1, i), X) for i in range(3)]
        assert C.degrees()[1] == 2 and sg(c2)
        disc = c1 * c1 - 4 * c2 * c0
        if sg(disc) > 0:
            for sign in (-1, 1):
                X[1] = (sign * disc.sqrt() - c1) / (2 * c2)
                s0 -= sign * sg(u * value(N.derivative(), u) * evaluate(F3, X))
    return n, s0, s1


def test(k, S, R, chi):
    k = Q(k)
    n, g0, g1 = exterior(k, S, R)
    xi, s, t1 = interior(k, S, R)
    g0 += s
    g1 += t1
    h = sg(4 * S[11] - 3 * S[13] * S[14])
    c0 = 9 + chi + (2 * S[14] ** 2 - 5 * S[12] > 0)
    deficit = c0 - n // 2 - xi + g0
    deg = (n - 4) * h + 2 * g1
    assert deg % 2 == 0
    print(
        "k,n,G0>,G1>,D,sides", k, n, g0, g1, deg, deficit + deg // 2, deficit - deg // 2
    )
    return xi, g0, g1, deg, deficit + deg // 2, deficit - deg // 2


if __name__ == "__main__":
    import sys

    ctx.prec = 1024
    # chi=0 here by the independent quadratic test in a-index-zero.md.
    expected = {
        1: (8, 1, 3, 6, 4, -2),
        2: (7, 2, 2, 4, 5, 1),
        4: (2, 1, 1, 2, 8, 6),
        8: (0, 1, 1, 2, 10, 8),
        16: (-2, 2, 0, 0, 12, 12),
        32: (-2, 1, 1, 2, 12, 10),
        64: (-3, 0, 0, 0, 11, 11),
    }
    for k in map(int, sys.argv[1:]) if len(sys.argv) > 1 else expected:
        assert test(k, s0, r0, 0) == expected[k]
