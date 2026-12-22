"""Specializations of the signed Laurent expansion in SMALL-44."""

from fractions import Fraction as Q

import numpy as np

MOD = 1009
O = 9
K = 86


def toq(x):
    x = Q(x)
    return x.numerator * pow(x.denominator, -1, MOD) % MOD


def mon(d=0, v=1, k=0):
    m = np.zeros((O, 2 * K + 1), dtype=np.int64)
    m[k, d + K] = toq(v)
    return m


def mul(*args):
    x = args[0] % MOD
    for a in args[1:]:
        if not isinstance(a, np.ndarray):
            x = x * toq(a) % MOD
            continue
        y = np.zeros_like(x)
        for i in range(O):
            for j in range(i + 1):
                if x[j].any() and a[i - j].any():
                    y[i] += np.convolve(x[j], a[i - j] % MOD)[K : 3 * K + 1]
        x = y % MOD
    return x


def pos(x):
    x = x.copy()
    x[:, : K + 1] = 0
    return x


def coeff(x, d, k):
    return int(x[k, d + K]) % MOD


def term(x, d):
    return x[:, d + K]


def sc(x, d):
    y = mon()
    y[:, K] = term(x, d)
    return y % MOD


def div(x, y):
    # Only the polynomial part and residue in X are retained.
    x = x.copy() % MOD
    d = next(i for i in range(K, -1, -1) if term(y, i).any())
    assert np.array_equal(term(y, d) % MOD, term(mon(), 0))
    out = mon(0, 0)
    for i in range(K - d, -2, -1):
        h = sc(x, i + d)
        if h.any():
            out += np.roll(h, i, axis=1)
            x -= mul(np.roll(h, i, axis=1), y)
            x %= MOD
    return out % MOD, x % MOD


def rem(x, y):
    q, r = div(x, y)
    return (r + mul(y, np.roll(sc(q, -1), -1, axis=1))) % MOD


def jet_log(jets):
    out = mon(0, 0)
    power = mon()
    for j in range(1, O):
        power = mul(power, jets)
        out += mul(power, Q((-1) ** (j + 1), j))
    return out % MOD


def jet_exp(jets):
    out = mon()
    power = mon()
    for j in range(1, O):
        power = mul(power, jets, Q(1, j))
        out += power
    return out % MOD


def binom_series(x, r):
    t = mon()
    power = mon()
    f = Q(1)
    for i in range(1, O):
        power = mul(power, x)
        f *= Q(r - i + 1, i)
        t += mul(power, f)
    return t % MOD


def shift(x, j):
    m = np.zeros_like(x)
    if j > 0:
        m[j:] = x[:-j]
    elif j < 0:
        m[:j] = x[-j:]
    else:
        m = x.copy()
    return m


def reduced(y, H, L, T):
    basis = [
        mul(T, T),
        mul(T, H),
        mul(H, H),
        mul(T, mon(2)),
        mul(T, mon(1)),
        T,
        mul(H, mon(3)),
        mul(H, mon(2)),
        mul(H, mon(1)),
        H,
        mul(L, mon(2)),
        mul(L, mon(1)),
        L,
        mon(3),
        mon(2),
        mon(1),
        mon(),
    ]
    rows = [24, 20, 16, 14, 13, 12, 11, 10, 9, 8, 6, 5, 4, 3, 2, 1, 0]
    d = {}
    for i, b in zip(rows, basis, strict=True):
        d[i] = term(y, i).copy() % MOD
        y = (y - mul(sc(y, i), b)) % MOD
    return d, y % MOD


def inv_S(S):
    Z = mul(S, mon(-8))
    X = mon()
    for _ in range(20):
        X = (mon() + mul(X, mon() - Z)) % MOD
    return mul(X, mon(-8))


def logs(S, L, T, A, B, r, eps, de):
    dA = mul(de, A)
    Be = mul(eps, B, binom_series(dA, Q(-1, 3)))
    common = jet_log(dA)
    F0 = jet_exp(pos(mul(common, Q(2, 3)) + jet_log(-Be + mul(Be, Be))))
    G0 = jet_exp(pos(mul(common, Q(1, 3)) + jet_log(Be)))
    R1 = T - mul(L - mon(0, r), S)
    R2 = -rem(mul(R1, L - mon(0, r)), S)
    gg = S + mul(de, R1) + mul(de, de, R2)
    G0 = mul(G0, gg)
    return F0, G0


def unbounded(seed):
    rng = np.random.default_rng(seed)
    u, v, l, m, cl, a, b, r, z, alpha, q4, q2, q1, q0, k, x, y, chi = map(
        int, rng.integers(1, 12, size=18)
    )
    beta = mon(0, 0)
    for i in range(2, 18):
        beta += mon(-i, int(rng.integers(-11, 12)))
    L = mon(4) + mon(2, l) + mon(1, m)
    D = L + mon(2, u) + mon(1, v)
    C0 = mul(L, cl) + mon(2, a) + mon(1, b)
    H = mul(L, D) + C0 + mon(3, k, 1)
    T = mul(L, H)
    S = H + mul(D, r) + mon(0, z) + mon(2, x, 1) + mon(1, y, 1)
    eps = mon(0, chi, 3)
    de = mon(0, chi, 2)
    sg = mon(0, chi, 1)
    J = mul(sg, Q(1, 18), H - mul(L, L)) + mul(
        de, Q(1, 3), L, mul(C0, r) - mul(L, z) + mul(D, r * r) + mon(0, r * z)
    )
    J = (
        J
        - mul(sc(J, 4), L)
        - np.roll(sc(J, 2), 2, axis=1)
        - np.roll(sc(J, 1), 1, axis=1)
        - sc(J, 0)
    )
    P = T + mul(H, alpha) + mul(L, q4) + mon(2, q2) + mon(1, q1) + mon(0, q0) + J
    B = P + beta
    A = mul(T, inv_S(S))
    assert not term(A, -1).any()
    F0, G0 = logs(S, L, T, A, B, r, eps, de)
    # Up to the tests below outer logarithms start with an old quartic of order five.
    rf = term(div(F0, H)[0], -1)
    rg = term(div(G0, H)[0], -1)
    assert not rf[:6].any(), rf
    assert not rg[:5].any(), rg
    _, df = reduced(F0, H, L, T)
    _, dg = reduced(G0, H, L, T)
    for j in [18, 17, 15]:
        assert not term(df, j).any(), (j, term(df, j))
    assert not term(dg, 7)[:5].any()

    def ck(val, want, where):
        assert not (int(val) - toq(want)) % MOD, (where, val, toq(want))

    tr = r * k + v * x + u * y
    ck(rg[5], chi**2 * Q(-tr, 2), "G residue")
    ck(
        rf[6],
        chi**2
        * (
            coeff(beta, -5, 0)
            + l * coeff(beta, -3, 0)
            + m * coeff(beta, -2, 0)
            + Q(tr, 3)
            + Q(11, 81) * chi * u * v
        ),
        "F residue",
    )


def take(x, j):
    y = mon(0, 0)
    y[0] = x[j] % MOD
    return y


def finite(seed, branch):
    global O, K
    O = 4
    K = 60
    rng = np.random.default_rng(seed)
    u, v, l, m, cl, a, b, r, z, alpha, q4, q2, q1, q0, x, y, tau = map(
        int, rng.integers(1, 12, size=17)
    )
    if branch:
        y = toq(Q(-v * x, u))
    else:
        tau = 0
    L = mon(4) + mon(2, l) + mon(1, m)
    D = L + mon(2, u) + mon(1, v)
    Theta = mon(2, x) + mon(1, y)
    C0 = mul(L, cl) + mon(2, a) + mon(1, b)
    H = mul(L, D) + C0
    R = H + mul(D, r)
    T = mul(L, H)
    S = R + mon(0, z) + Theta
    P = T + mul(H, alpha) + mul(L, q4) + mon(2, q2) + mon(1, q1) + mon(0, q0)
    Pc = P - mul(L, Q(2 * tau, 3))
    A = mul(T, inv_S(S))
    assert not term(A, -1).any()
    eps = mon(0, 1, 1)
    de = mon(0, tau, 1)
    beta = mon(0, 0)
    for i in range(2, 18):
        beta += mon(
            -i,
            Q(2 * tau, 3) * coeff(A, -i, 0)
            if i in [2, 3, 5]
            else int(rng.integers(-11, 12)),
        )

    def test(tail):
        f, _ = logs(S, L, T, A, P + tail, r, eps, de)
        J = mon(0, 0)
        for j, Z in [(18, mul(L, mon(2))), (17, mul(L, mon(1))), (15, mon(3))]:
            _, rem = reduced(take(f, 3) + mul(P, J, 2), H, L, T)
            J -= mul(Z, Q(coeff(rem, j, 0), 2))
        f, g = logs(S, L, T, A, P + tail + shift(J, 1), r, eps, de)
        assert not term(div(f, H)[0], -1)[:3].any()
        _, rem = reduced(f, H, L, T)
        for j in [18, 17, 15]:
            assert not term(rem, j).any(), (j, term(rem, j))
        M = take(f, 2) - mul(Pc, Pc) - mul(Pc, L, tau) + mul(R, Theta, tau)
        d, rem = reduced(M, H, L, T)
        assert not rem.any()
        for j in [24, 20, 16, 14, 13, 11, 10, 9]:
            assert d[j][0] == 0, (j, d[j][0])
        dG, remG = reduced(take(g, 1) - mul(S, Pc), H, L, T)
        assert not remG.any()
        for j in [24, 20, 16, 14, 13, 11, 10, 9, 6, 5, 3]:
            assert dG[j][0] == 0, (j, dG[j][0])
        G = take(g, 2)
        resG = coeff(div(G, H)[0], -1, 0)
        dB, remB = reduced(G, H, L, T)
        assert all(not term(remB, j).any() for j in range(8, 30))
        return np.array([int(d[j][0]) for j in [6, 5, 3]] + [resG, int(dB[11][0])])

    q = test(beta)
    for i in [6, 7, 9]:
        change = (test(beta + mon(-i)) - q) % MOD
        W = mul(P, mon(-i))
        dw, _ = reduced(W, H, L, T)
        a0, b0, c0 = [toq(Q(3 * int(dw[j][0]), 2)) for j in [6, 5, 3]]
        assert (
            (change - np.array([a0, b0, c0, -y * a0 - x * b0 - r * c0, -c0])) % MOD == 0
        ).all(), (change, [a0, b0, c0])
        assert change[[6, 7, 9].index(i)] == toq(Q(3, 2))
    # Remaining columns in the reciprocal-position test.
    k = D - L
    C_R = C0 + mul(D, r)
    a_star = alpha - r
    qpoly = Pc - mul(R, L) - mul(R, a_star)
    qvec = qpoly - mul(sc(qpoly, 4), L) - sc(qpoly, 0)
    gvec = mul(k, a_star) - C_R + mul(sc(C_R, 4), L) - Theta
    for sigma in [0, 1, 379]:
        w = gvec - mul(k, sigma)
        zvec = qvec - mul(w, sigma)
        reduced_product = mul(Pc, D) - mul(S + mul(D, sigma), R + w)
        check, remainder = reduced(
            reduced_product - mul(zvec, D) + mul(w, Theta), H, L, T
        )
        assert not remainder.any()
        assert all(not check[j].any() for j in [24, 20, 16, 14, 13, 11, 10, 9, 6, 5, 3])
    O = 9
    K = 86


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    for seed in range(1, 4):
        unbounded(seed)
        finite(seed, 0)
        finite(seed, 1)
        print("Unbounded and both finite cases passed, seed", seed)
