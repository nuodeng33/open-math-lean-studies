"""Second coefficient check for the pre-existing dyadic boxes in rational_multiplier.py."""

from math import isqrt

from rational_multiplier import (
    BITS,
    SCALE,
    D,
    F,
    I,
    Ival,
    X,
    centers,
    certify,
    det,
    divmod1,
    guard,
    linsolve,
    mul,
    plus,
    power,
    sc,
    scalar,
    shifted,
    system,
)

# Laurent polynomials in h are dictionaries of ordinary X-polynomials.
# Constant h-series and constant X-polynomials are promoted explicitly.
zero = Ival(0)
one = Ival(1)


def rt(a):
    assert a.pos()
    return I(isqrt(a.lo * SCALE), isqrt(a.hi * SCALE) + 1)


def nth(a, j):
    return a[j] if 0 <= j < len(a) else zero


def en(a):
    return {0: a if isinstance(a, list) else [a]}


def add(*args):
    keys = set().union(*(a.keys() for a in args))
    return {i: plus(*(a[i] for a in args if i in a)) for i in keys}


def times(c, A, shift=0):
    return {i + shift: sc(c, x) for i, x in A.items()}


def product(*args, hi=6):
    z = args[0]
    for A in args[1:]:
        w = {}
        for i, f in z.items():
            for j, g in A.items():
                if i + j <= hi:
                    w[i + j] = plus(w.get(i + j, [0]), mul(f, g))
        z = w
    return z


def comp(A, i, j=0):
    return nth(A.get(i, []), j)


def proj(A, j):
    return {i: [nth(f, j)] for i, f in A.items()}


def inv1(A, order=4):
    c = one / comp(A, 0)
    y = {0: [c]}
    for i in range(1, order + 1):
        y[i] = [-c * sum(comp(A, j) * comp(y, i - j) for j in range(1, i + 1))]
    return y


def binary(a, b):
    return {0: [a], 1: [b]}


def hc(M, v):
    return [sum(a * b for a, b in zip(row, v)) for row in M]


def hcp(M, v):
    return [plus(*(sc(a, b) for a, b in zip(row, v))) for row in M]


def shape(l, k):
    # Here X is temporarily the formal variable u of the transfer.
    m = add(
        en([F(-1, 8), 0, F(1, 2), 0, 1]),
        product(l, en(X(1))),
        k,
        times(F(1, 2), product(l, l)),
    )
    j = add(
        en(X(3)),
        product(l, en(X(2))),
        product(k, en(X(1))),
        product(l, add(en(F(1, 2)), times(-1, k))),
    )
    P = add(m, j)
    Q = add(m, times(-1, j))
    negpq = times(-1, product(P, Q))
    return m, j, P, Q, proj(negpq, 2), proj(negpq, 1)


def inv_transfer(P, Q):
    cols = (
        [mul(Q[0], X(j)) for j in range(3)]
        + [mul(P[0], X(j)) for j in range(3)]
        + [[one]]
    )
    m = [[Ival(nth(col, i)) for col in cols] for i in range(7)]
    inv = [linsolve(m, [Ival(int(i == j)) for i in range(7)]) for j in range(7)]
    return list(zip(*inv))


def rhs_transfer(z, label):
    v = hc(z, label)
    return (
        [(v[i] + v[i + 3]) / 2 for i in range(3)],
        [(v[i] - v[i + 3]) / 2 for i in range(3)],
        v[6],
    )


def make_N(mode, box):
    if mode == "one44":
        shift = -44 * box[0] / 56
        return mul(shifted(D, shift, 12), shifted(X(44)[::-1], box[0] + shift, 44))[
            ::-1
        ]
    t = box[5]
    u = box[6] if mode == "two" else zero
    shift = -(32 * t + 44 * u) / 56
    A = X(32)
    if mode == "one32":
        _, _, _, g, _ = system(box, mode)
        A[4] = g["plane"].v * 11 / (84 * t)
    return mul(
        shifted(D, shift, 12),
        shifted(D, u + shift, 12),
        shifted(A[::-1], t + u + shift, 32),
    )[::-1]


def base(mode):
    # From displacement < 2^-180 and contraction < 2^-60 in certify().
    rad = 1 << (BITS - 179)
    box = [I(v - rad, v + rad) for v in centers[mode]]
    _, _, _, _, r = system(box, mode)
    N = make_N(mode, box)
    R, A, B, DD = ([scalar(x) for x in r[key]] for key in ("R", "A", "B", "D"))
    k, rr, t0, tau, lam, kap = (
        scalar(r[key]) for key in ("k", "r", "t", "tau", "Lambda", "kap")
    )
    H = plus(power(R, 2), A)
    _, _, P, Q, _, _ = shape(en(zero), en(k))
    Minv = inv_transfer(P, Q)
    mB, jB, _ = rhs_transfer(Minv, [0, 0, 0, 0, 0, 4, 0])
    aB = jB[2]
    m1B = mB[1]
    astar = -(64 * k**2 - 24 * k + 3) / (16 * k * (2 * k - 1) ** 2 * (6 * k - 1))
    mstar = -(32 * k**2 - 15 * k + 2) / (2 * (2 * k - 1) ** 2 * (6 * k - 1))
    zstar = -(4 * k - 1) / (2 * (2 * k - 1))
    t = 1 - 4 * k
    v = 1 - 6 * k
    w = 16 * k * k - 4 * k + 1
    dp = (1 - 2 * k) * (1 - 4 * k - 8 * k * k)
    gg = -w / (16 * k * (1 - 2 * k) ** 3 * v)
    aa = t**4 * v
    bb = t * v * w + lam * gg * dp * t**2 * v
    cc = 4 * k * w + lam * gg * dp * w
    xi = 1 + (-bb + rt(bb * bb - 4 * aa * cc)) / (2 * aa)
    K = (zstar**2 * xi + mstar - 1) / (2 * astar)
    p = rt(K / (xi - 1))
    L = p * rt(xi)
    zeta = 2 * K * aB - m1B
    Zexpr = plus(B, sc(-rr, DD))
    zA = Zexpr[6] / A[6]
    lack = plus(Zexpr, sc(-zA, A))
    assert not (lack[4] - kap).nz() and not (lack[3] - kap * t0).nz()
    zv = sc(zeta / (2 * p), [zA, kap, lack[2], lack[1]])
    z0 = [zero, k, zero, zero, p, L] + zv + [p, -L] + zv
    return R, A, H, Minv, z0, t0, tau, N


def split(A, R):
    out = []
    while A:
        if len(A) < len(R):
            out.append(A)
            break
        A, R0 = divmod1(A, R)
        out.append(R0)
    return out


def high_rows(base, d):
    R, A, H, Minv, z0, t0, tau, N = base
    z = [binary(x, dx) for x, dx in zip(z0, d)]
    ell, k, theta, T = z[:4]
    m, j, P, Q, omega, beta = shape(ell, k)
    # Coefficients of the shape-dependent scalar transfer for label "2".
    s2 = {}
    for n in range(5):
        rhs = [zero] * 7
        rhs[0] = -comp(omega, n)
        if n == 0:
            rhs[6] = 4
        for a in range(1, min(n, 2) + 1):
            rhs = plus(
                rhs, sc(-1, mul(Q[a], s2[n - a][:3])), sc(-1, mul(P[a], s2[n - a][3:6]))
            )
        s2[n] = hc(Minv, rhs)
    c = {i: [(v[2] - v[5]) / 2] for i, v in s2.items()}
    zst = add(en(1), {i: [(v[4] - v[1]) / 2] for i, v in s2.items()})
    m21 = {i: [(v[1] + v[4]) / 2] for i, v in s2.items()}
    gamma = add(proj(s2, 6), times(-1, product(beta, c)))
    # Ordinary degree-six coefficient polynomials in the u expansion.
    coeff = split(N, R)
    x17 = split(X(17), R)
    f = {}
    g = {}
    w = {}
    for n in range(2, 7):
        rhs = [[zero] for _ in range(7)]
        rhs[8 - n] = coeff[8 - n]
        rhs[0] = plus(rhs[0], sc(-comp(omega, n - 2), A))
        for q, x in enumerate(x17):
            rhs[q] = plus(rhs[q], sc(4 * comp(T, n + q - 6), x))
        for a in range(1, min(n - 2, 2) + 1):
            for i in range(3):
                for q in range(5):
                    rhs[i + q] = plus(
                        rhs[i + q],
                        sc(-comp(Q, a, q), f[n - a][i]),
                        sc(-comp(P, a, q), g[n - a][i]),
                    )
        for a in range(2, n):
            for b in (n - a, n + 1 - a):
                if b < 2:
                    continue
                for i in range(3):
                    for q in range(3):
                        high, low = divmod1(mul(f[a][i], g[b][q]), R)
                        idx = i + q + int(a + b > n)
                        rhs[idx] = plus(rhs[idx], sc(-1, high if a + b > n else low))
        sol = hcp(Minv, rhs)
        f[n], g[n], w[n] = sol[:3], sol[3:6], sol[6]
    C = {0: R}
    M = {}
    Jh = {}
    # Both M and Jh use h^-4 in (12).
    Rp = [power(R, i) for i in range(5)]
    for a in range(3):
        for i in range(5):
            M = add(M, {a + i - 4: sc(comp(m, a, i), Rp[i])})
            Jh = add(Jh, {a + i - 4: sc(comp(j, a, i), Rp[i])})
    for n in range(2, 7):
        C[n - 1] = sc(F(1, 2), plus(f[n][2], sc(-1, g[n][2])))
        for i in range(3):
            if n + i - 4 <= 3:
                M = add(M, {n + i - 4: sc(F(1, 2), mul(plus(f[n][i], g[n][i]), Rp[i]))})
                Jh = add(
                    Jh,
                    {
                        n + i - 4: sc(
                            F(1, 2), mul(plus(f[n][i], sc(-1, g[n][i])), Rp[i])
                        )
                    },
                )
    Ah = product(
        inv1(gamma),
        add(
            times(1, w, -2),
            times(-1, product(beta, {i: p for i, p in C.items() if i}), -1),
        ),
        hi=4,
    )
    Rh = add(C, times(-1, product(c, Ah, hi=4), 1))
    assert all(not (comp(Ah, 0, i) - A[i]).nz() for i in range(7))
    t = add(en(t0), times(1, theta, 1))
    quartic = add(en(X(4)), product(t, en(X(3))))

    def pi(f):
        return add(
            product(proj(Ah, 6), proj(f, 5)),
            times(-1, product(proj(Ah, 5), proj(f, 6))),
        )

    def sig(f):
        def bar(i):
            return add(
                product(proj(Ah, 6), proj(f, i)),
                times(-1, product(proj(Ah, i), proj(f, 6))),
            )

        return add(bar(3), times(-1, product(t, bar(4))), times(-tau, bar(5)))

    rows = []
    for offset in (4, 10):
        p, L, zA, zT, z2, z1 = z[offset : offset + 6]
        dd = add(times(2, product(c, L, L)), times(2, product(zst, L)), times(-1, m21))
        y = times(F(1, 2), product(dd, inv1(p), hi=4))
        Z1 = add(
            product(zA, Ah),
            product(zT, quartic),
            product(z2, en(X(2))),
            product(z1, en(X(1))),
        )
        Z = add(times(1, product(p, Rh), -1), product(y, Ah), times(1, Z1, 1))
        B = add(en(H), times(1, product(L, C), -1))
        gap = add(
            product(B, B, hi=3),
            times(-1, product(Z, Z, hi=3)),
            times(-1, M),
            times(-2, product(L, Jh, hi=3)),
        )
        fr = {}
        gr = {}
        for a in range(-4, 4):
            rr = gap.get(a, [zero])
            assert all(not Ival(x).nz() for x in rr[15:])
            gr[a], fr[a] = divmod1(plus(rr[:15], sc(-nth(rr, 14), H)), R)
        g0 = proj(gr, 0)
        gr = add(gr, times(-1, g0))
        fr = add(fr, times(-1, product(g0, add(Rh, en(sc(-1, R))), hi=3)))
        rows += [proj(gr, i) for i in [6, 4, 2, 1]] + [
            pi(gr),
            times(1, pi(fr), 1),
            times(1, sig(gr), -1),
            sig(fr),
        ]
    for row in rows:
        assert all(not Ival(comp(row, i)).nz() for i in range(-5, 1))
    return [Ival(comp(row, 1)) for row in rows], [Ival(comp(row, 2)) for row in rows]


def cert(mode):
    certify(mode)
    print("guard", mode)
    data = base(mode)
    a, _ = high_rows(data, [zero] * 16)
    J = []
    for i in range(16):
        x = [zero] * 16
        x[i] = one
        v, _ = high_rows(data, x)
        J.append([b - c for b, c in zip(v, a)])
    J = list(map(list, zip(*J)))
    guard(det(J), "Jacobian", digits=18)
    d = linsolve(J, [-x for x in a])
    v, w = high_rows(data, d)
    assert all(not x.nz() for x in v)
    dd = linsolve(J, [-x for x in w])
    guard(-dd[3], "Lambda minus c")
    assert (-dd[3]).pos() == (mode == "one44")
    assert (-dd[3]).nz()
    # Recompute for two independent changes of low coefficients.
    # Only the change of the seventeenth coefficient shifts Lambda.
    for j in [16, 17]:
        perturbed = data[:-1] + (plus(data[-1], X(j)),)
        first, second = high_rows(perturbed, d)
        assert all(not w.nz() for w in first)
        effect = dd[3] - linsolve(J, [-w for w in second])[3]
        assert not (effect - F(int(j == 17), 4)).nz()
    print("second coefficient and rows 16, 17 PASS")
    return data, J, d, -dd[3]


if __name__ == "__main__":
    for mode in centers:
        cert(mode)
