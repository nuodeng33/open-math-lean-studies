"""Direct polynomial interpolation certificate for the two marked C folds."""

from flint import nmod_mat, nmod_poly

if not __debug__:
    raise RuntimeError("asserts required")
p = 1009


def mat(a):
    return nmod_mat(a, p)


def pol(a):
    return nmod_poly(a, p)


def x(i):
    return pol([0] * i + [1])


def vals(f, n):
    assert f.degree() < n
    return [int(f[i]) for i in range(n)]


def mulsum(c, u):
    assert len(c) == len(u)
    return sum((f * int(a) for f, a in zip(u, c)), pol([]))


def pair(k, f):
    return sum(k[i] * int(f[i]) for i in range(f.degree() + 1)) % p


def col(A, j=0):
    return [int(A[i, j]) for i in range(A.nrows())]


def vec(v):
    return mat([[int(a)] for a in v])


def shift(v, w, a=1):
    return [(int(b) + a * int(c)) % p for b, c in zip(v, w, strict=True)]


def unit(n, i):
    return [int(i == j) for j in range(n)]


def generator():
    a = 1
    z = []
    for _ in range(43):
        a = (48271 * a) % 2147483647
        z.append(a % p)
    return z


def circuit(z, details=False):
    L = x(4) + x(2) * z[0] + x(1) * z[1]
    H = x(8) + mulsum(z[2:8], [x(i) for i in [6, 5, 4, 3, 2, 1]])
    E = [x(j) for j in [4, 2, 1]]
    U = [H] + E
    V = [H * L] + U + [x(0)]
    M = V[0] + mulsum(z[8:12], U)
    R = H + mulsum(z[12:15], E)
    N = mulsum(z[15:19], U)
    if len(z) == 31:
        P = (M + N) * (M - N)
        D = R + x(0) * z[19]
        Y = (P + mulsum(z[20:25], V[:-1])) * D + mulsum(z[25:31], V)
        return (Y, P, D) if details else Y
    assert len(z) == 43
    K = mulsum(z[19:23], U)
    t = z[23]  # use signed spacing, not its square
    plus = (M + N + (R + K) * t) * (M - N + (R - K) * t)
    minus = (M + N - (R + K) * t) * (M - N - (R - K) * t)
    B = M * R - N * K
    assert plus - minus == B * (4 * t)
    F = (plus + minus) * pow(2, -1, p) + B * z[24] + mulsum(z[25:31], V)
    G = B + mulsum(z[31:37], V)
    Y = F * G + mulsum(z[37:43], V)
    return (Y, F, G, H, L, V, M, N, R, K) if details else Y


# Along affine parameter lines the degrees are at most ten and six.
# Interpolate all coefficients simultaneously, with no automatic differentiation.
weights = {
    m: mat([[pow(i, j, p) for j in range(m + 1)] for i in range(m + 1)]).inv()
    for m in [6, 10]
}


def derivatives(z, b):
    n = len(z)
    m = {31: 6, 43: 10}[n]
    table = mat([vals(circuit(shift(z, b, i)), n + 2) for i in range(m + 1)])
    coeff = weights[m] * table
    assert all(not coeff[i, j] for i in range(1, m + 1) for j in [n, n + 1])
    return [int(coeff[1, j]) for j in range(n)], [
        int(2 * coeff[2, j]) % p for j in range(n)
    ]


def differential(z):
    return mat([derivatives(z, unit(len(z), i))[0] for i in range(len(z))]).transpose()


def normalized_kernel(J, piv=None):
    basis, n = J.nullspace()
    assert n == 1
    v = col(basis)
    if piv is not None:
        inv = pow(v[piv], -1, p)
        v = [(a * inv) % p for a in v]
    return v


def ordinary(z, k):
    J = differential(z)
    assert J.rank() == len(z) - 1
    assert normalized_kernel(J.transpose(), 3) == k
    v = normalized_kernel(J)
    _, a = derivatives(z, v)
    fold = sum(b * c for b, c in zip(k, a)) % p
    assert fold
    return fold


def seven_point():
    z = generator()
    for t in range(1, 8):
        z[23] = t
        J = differential(z)
        R = differential(shift(z, unit(43, 38))) - J
        assert R.rank() <= 6
        # Check degree two by matching more points than the raw rank bound.
        c = int(J.det())
        f = int((J + R).det())
        g = int((J - R).det())
        b = (f - g) * pow(2, -1, p) % p
        a = ((f + g) * pow(2, -1, p) - c) % p
        assert a
        assert all(
            int((J + R * i).det()) == (a * i * i + b * i + c) % p for i in range(7)
        )
        roots = [i for i in range(p) if (a * i * i + b * i + c) % p == 0]
        if not roots:
            continue
        i = roots[0]
        assert (2 * a * i + b) % p
        zz = shift(z, unit(43, 38), i)
        K = differential(zz)
        assert K == J + R * i
        k = normalized_kernel(K.transpose(), 3)
        print(
            "upper t, quadratic ascending, shift, new z38, fold:",
            t,
            [c, b, a],
            i,
            zz[38],
            ordinary(zz, k),
        )
        Y, F, *_ = circuit(zz, True)
        k += [0] * 6
        k[44] = -pair(k, Y) % p
        k[48] = -pair(k, F**2) % p
        assert not pair(k, Y) and not pair(k, F**2)
        return zz, k
    raise AssertionError("no supplied witness")


def recover(z, k, t, relax):
    _, F, G, H, L, V, M, N, R, K = circuit(z, True)
    E = [x(j) for j in (4, 2, 1)]
    T = H * L
    S = [x(j) for j in range(7)] + [H * x(j) for j in range(7)] + [H**2, H * T]
    assert mat([vals(f, 21) for f in S]).rank() == 16
    assert mat([vals(f * g, 25) for f in V for g in V]).rank() == 17
    A = M + R * t
    B = N + K * t
    marked = (A + B) * (A - B)
    other = (M - N - (R - K) * t) * (M + N - (R + K) * t)
    ell = (2 * t - z[24]) % p
    ell_other = (-2 * t - z[24]) % p
    assert not pair(k, F * F) and not pair(k, F * G)
    assert not pair(k, G * G)

    def mu(f):
        return pair(k, (F - G * ell_other) * f)

    family = [V[0]] + V[1:5] + [v * e for v in (A + B, A - B) for e in V[1:5]] + [G]
    assert all(not mu(d) for d in V + family + [other - marked])
    # This is stronger than the derivative identities for fixed leading coefficients.
    assert all(not mu(v * e) for v in (A + B, A - B) for e in V)
    assert not mu(marked)

    def quotient_by_V(f):
        g = f
        for v in V:
            g = g - v * int(g[v.degree()])
        return g

    assert not quotient_by_V(marked - F - G * ell)
    assert not quotient_by_V(other - F - G * ell_other)
    # Retain the full annihilator of the marking differential, with NO extra G condition.
    Qbase = mat([vals(f, 21) for f in V + family[:-1]])
    print("rank Qbase", Qbase.rank())

    rerows = []
    for j in range(16):
        if mat(
            Qbase.tolist() + [vals(S[r], 21) for r in rerows + [j]]
        ).rank() > Qbase.rank() + len(rerows):
            rerows.append(j)
    print("complement", rerows)
    assert len(rerows) == 2
    assert rerows == [3, 5]
    # Use a basis element of ann Qbase with nonzero value on G.
    basis0, _ = Qbase.nullspace()
    eta0 = next(col(basis0, j) for j in range(7) if pair(col(basis0, j), G))
    eta0 = [c * pow(pair(eta0, G), -1, p) % p for c in eta0]

    def eta(f):
        return pair(eta0, f)

    assert eta(G) == 1 and not mu(G)
    dtest = [4, 2, 1, 3, 5] + ([6] if relax else [])
    mat5 = mat(
        [
            [pair(k, x(j) * e) for e in E + [x(0)]]
            + [-mu(x(j))]
            + ([-eta(x(j))] if relax else [])
            for j in dtest
        ]
    )
    dv = col(mat5.solve(vec([-pair(k, H * x(j)) for j in dtest])))
    D = H + mulsum(dv[:4], E + [x(0)])
    sigma = int((((D - H) * L**2) % H)[7])
    assert sigma and (int((marked % (D * H))[15]) + sigma) % p == 0
    a = dv[4]
    b = dv[5] if relax else 0
    assert a and bool(b) == relax
    print(
        "mark,relaxed", ell, relax, "det", mat5.det(), "sigma", sigma, "solutions", dv
    )
    cons = [D * f for f in S] + [marked] + V
    right = [(a * mu(f) + b * eta(f)) % p for f in S] + [0] * 7
    coef = mat([vals(f, 31)[14:] for f in cons])
    rhs = [(c - pair(k[:14] + [0] * 17, f)) % p for f, c in zip(cons, right)]
    aug = mat([list(row) + [c] for row, c in zip(coef.tolist(), rhs)])
    basis, dim = coef.nullspace()
    rr, rk = aug.rref()
    assert rk == coef.rank() == 11 and dim == 6
    nu = k[:14] + [0] * 17
    piv = []
    for i in range(rk):
        j = next(j for j in range(17) if rr[i, j])
        piv.append(j + 14)
        nu[j + 14] = int(rr[i, 17])
    print("pivots of ascending elimination", piv)
    assert piv[:9] == list(range(14, 23))
    dirn = [[0] * 14 + col(basis, j) for j in range(6)]
    assert all(not any(v[:23]) for v in dirn)
    assert [pair(nu, f) for f in cons] == right
    Aco = shift(z[8:12], [1] + z[12:15], t)
    Bco = shift(z[15:19], z[19:23], t)
    z0 = z[:8] + Aco + dv[:3] + Bco + [dv[3]] + [0] * 5 + [0] * 6
    assert circuit(z0, True)[1:] == (marked, D)
    # Read all 31 rows of the stationarity system, no selected submatrix assumed.
    J = differential(z0)
    vec0 = J.transpose() * vec(nu)
    cols = [J.transpose() * vec(v) for v in dirn]
    for i in range(20, 25):
        delta = differential(shift(z0, unit(31, i))) - J
        assert all(not (delta.transpose() * vec(v)) for v in dirn)
        cols.append(delta.transpose() * vec(nu))
    sys = mat([col(c) for c in cols]).transpose()
    active = [i for i in range(31) if any(sys[i, j] for j in range(11)) or vec0[i, 0]]
    assert active == list(range(8)) + [12, 13, 14]
    sq = mat([sys.tolist()[i] for i in active])
    print("det11", sq.det())

    def solve(t, h):
        start = z0[:25] + [t, h] + [0] * 4
        vec0 = differential(start).transpose() * vec(nu)
        sol = col(sq.solve(vec([-int(vec0[i, 0]) for i in active])))
        assert sys * vec(sol) == -vec0
        v = nu
        for c, y in zip(sol[:6], dirn):
            v = shift(v, y, c)
        zz = start[:20] + sol[6:] + start[25:]
        return zz, v

    zz, v = solve(1, 1)
    j = 14 + int(relax)
    assert v[:j] == k[:j] and v[j] != k[j]
    print(
        "rank",
        differential(zz).rank(),
        "fold",
        ordinary(zz, v),
        "nonmatching row",
        j,
        k[j],
        v[j],
    )
    return solve


def diff(A, B):
    return shift(A, B, -1)


def add(A, B):
    return shift(A, B)


def kernel(J):
    if J.rank() < 30:
        return [0] * 31
    n = normalized_kernel(J)
    piv = next(i for i, c in enumerate(n) if c)
    Q = mat(J.tolist())
    for j in range(31):
        Q[3, j] = int(j == piv)
    return [a * int(Q.det()) * pow(n[piv], -1, p) % p for a in n]


def jet(z, V):
    values = mat([vals(circuit(shift(z, V, i)), 33) for i in range(7)])
    table = weights[6] * values
    return [int(2 * table[2, j]) % p for j in range(31)], [
        int(6 * table[3, j]) % p for j in range(31)
    ]


def cusp_test(fn):
    base, l0 = fn(0, 0)
    u, l1 = fn(1, 0)
    v, l2 = fn(0, 1)
    du = diff(u, base)
    dv = diff(v, base)
    a, b = dv[20], -du[20]
    dz = shift([a * c % p for c in du], dv, b)
    dn = shift([a * c % p for c in diff(l1, l0)], diff(l2, l0), b)
    J0 = differential(base)
    dJ = differential(add(base, dz)) - J0
    row = 0

    def ev(t):
        point = shift(base, dz, t)
        nu = shift(l0, dn, t)
        J = J0 + dJ * t
        W = kernel(J)
        if not W[row]:
            return None
        sub = mat(J.tolist())
        for j in range(31):
            sub[3, j] = int(j == row)
        assert int(sub.det()) == W[row]
        dy2, dy3 = jet(point, W)

        def dotnu(x):
            return sum(int(y) * int(z) for y, z in zip(x, nu)) % p

        def mixed(q):
            return (
                (dotnu(jet(point, add(q, W))[0]) - dotnu(dy2) - dotnu(jet(point, q)[0]))
                * pow(2, -1, p)
                % p
            )

        rhs = dy2[:]
        rhs[3] = 0
        y = col(sub.solve(vec(rhs)) * W[row])
        C = (W[row] * dotnu(dy3) - 3 * mixed(y)) % p
        return [dotnu(dy2), W[row], mixed(unit(31, 3)), C]

    # v has degree <=3, adjoint entries <=30, mixed derivatives affine.
    pairs = [(i, ev(i)) for i in range(52)]
    pairs = [(i, a) for i, a in pairs if a is not None][:48]
    assert len(pairs) == 48
    X = mat([[pow(i, j, p) for j in range(48)] for i, a in pairs])
    A = X.solve(mat([a for i, a in pairs]))
    f, r, u, c = [pol(col(A, j)) for j in range(4)]
    assert f.degree() == 5 and r.degree() <= 3 and u.degree() <= 5 and c.degree() <= 42
    print("degrees", [a.degree() for a in (f, r, u, c)])
    g = [f.gcd(a) for a in (f.derivative(), r, u, c)]
    print("quintic", f)
    print("gcds with slope, cofactor, unfolding, cusp", g)
    assert all(a.degree() == 0 for a in g)


if __name__ == "__main__":
    z, k = seven_point()
    for t in (2, -2):
        for relax in (False, True):
            solve = recover(z, k, t, relax)
            cusp_test(solve)
    print("PASS")
