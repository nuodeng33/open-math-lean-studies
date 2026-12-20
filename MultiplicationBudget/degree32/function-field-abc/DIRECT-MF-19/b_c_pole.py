"""The simple constant pole of the first factor in the ordered B chart."""

from b_alpha15 import alpha0 as alpha_chart
from b_alpha15 import poly
from b_fifteen_orient import D, Q, X, ba, beta_chart, jac, order, res, seed, upper, v0

PP, MM, sgn = (ba[k] for k in ("PP", "MM", "sgn"))


def source(z):
    d = poly(z[:7], [6, 5, 4, 3, 2, 1, 0]) + X**8
    A, B, chi = d[6], d[5], d[3]
    m = poly(z[7:17], [10, 9, 8, 6, 5, 4, 3, 2, 1, 0]) + X**12
    m += X**7 * (chi + A * m[9] + B * m[10] - 2 * A * B)
    n = z[17] * d + poly(z[18:22], [4, 2, 1, 0])
    f = poly(z[22:26], [4, 2, 1, 0])
    beta = z[26]
    e = poly(z[27:], [4, 2, 1, 0])
    return d, m, n, f, beta, e


def out_B(z):
    d, m, n, f, beta, e = source(z)
    return d * (m**2 - n**2 + beta) + (m + n) * f + e


def BA(z):
    d, m, n, f, beta, e = source(z)
    T = m + n
    Q = m - n
    A, B, chi = d[6], d[5], d[3]
    k, ell = m[10] - A, m[9] - B
    h = chi - A * ell - B * k + 2 * k * ell
    alpha = -2 * z[17]
    H = d - d[0]
    V = (d * Q + f) // T
    P = d * Q + f - V * T
    R = d * beta + e
    C = V[0]
    b = C - d[0]
    a = T[8] - d[4] - A * k + alpha / 2
    J = X**4 + k * X**2 + ell * X + a - alpha / 2
    W = T - H * J
    F, G, j, s = W[6], W[5], W[3], W[4]
    u0 = W - s * J
    e2 = P[10] + alpha * F
    e1 = P[9] + alpha * (G - A * h)
    args = [
        k,
        ell,
        chi,
        H[4],
        H[2],
        H[1],
        a,
        C,
        e2,
        e1,
        P[8],
        F,
        G,
        P[4],
        j,
        P[2],
        P[1],
        P[0],
        R[8],
        R[4],
        R[2],
        R[1],
        R[0],
        A,
        B,
        alpha,
        u0[2],
        u0[1],
        s,
        u0[0],
        b,
    ]
    assert beta_chart(args, False) == out_B(z)
    return args


def map_chart(z):
    d, m, n, f, _, e = source(z)
    ep = z[26]
    W0 = z[21]
    a = n - W0
    return d * (m**2 + a + W0 - ep**2 * a**2 / 4) + (m - ep * a / 2) * f + e


def old(z):
    ep = z[26]
    return (
        z[:17]
        + [-ep * u / 2 for u in z[17:21]]
        + [1 / ep]
        + z[22:26]
        + [1 / ep**2 + z[21]]
        + [z[27 + i] - z[22 + i] / ep for i in range(4)]
    )


def check_one(y):
    dba = jac(BA, y)
    assert map_chart(v0(y)) == out_B(old(v0(y)))
    d0 = jac(old, y)
    assert dba == 32 and d0 == Q(y[26] ** 2, 16)
    y = y.copy()
    y[26] = 0

    def mat(a, slots):
        Y = map_chart(a)
        return [Y[k] for k in slots]

    d31 = jac(lambda a: mat(a, order), y)
    short15 = [i for i in order if i != 15]
    d30 = jac(lambda a: mat(a[:26] + [D(0)] + a[26:], short15), y[:26] + y[27:])
    d303 = jac(lambda a: mat(a[:26] + [D(0)] + a[26:], order[:-1]), y[:26] + y[27:])
    print(dba, d0, d31, d30, d303, "signs", sgn(d31), sgn(d30), sgn(d303))
    assert tuple(int(x) % 65521 for x in (d31, d30, d303)) == (53087, 30437, 52077)
    print("mod65521", int(d31) % 65521, int(d30) % 65521, int(d303) % 65521)


def con(z, chart=map_chart):
    z = z.copy()
    z[26] = 0
    cols = []
    for i in range(31):
        if i != 26:
            aa = [D(val, int(j == i)) for j, val in enumerate(z)]
            yy = chart(aa)
            cols.append([yy[j].y for j in range(31)])
    ma = MM([[row[j] for j in range(31) if j != 3] for row in cols])
    rhs = MM([[-row[3]] for row in cols])
    out = ma.solve(rhs)
    n = list(out.entries())
    n.insert(3, Q(1))
    return n, chart(v0(z)).x


def unique(z, chart=map_chart):
    c, Y = con(z, chart)
    M, N = Y[30], Y[29]
    j = Y[27] / 3 - M * N / 6
    A = PP([0, 1])
    L = 2 * c[5] + 5 * A - M
    N0 = -2 * (c[8] + j) + A * (N - 2 * c[6])
    assert L.gcd(N0).degree() == 0
    V = (4, 2, 1)
    gram = MM([[c[i + j] for j in V] for i in V])
    assert gram.det()
    H = gram.inv()
    D = [PP([]) for i in range(9)]
    D[8] = L
    D[6] = A * L
    D[5] = N0
    D[3] = -sum(c[k] * D[k] for k in (5, 6, 8))
    for j0, i in enumerate(V):
        D[i] = -sum(
            H[j0, q] * sum(c[k + ell] * D[k] for k in (3, 5, 6, 8))
            for q, ell in enumerate(V)
        )
    y = sum(c[i + j] * D[i] * D[j] for i in range(9) for j in range(9))
    assert y.degree() == 4
    assert y.gcd(L).degree() == 0
    # Solve D M^2=Y leading down to degree 20. m[n] scaled by L^n.
    m = [PP([1])]
    for n in range(1, 13):
        r0 = Y[32 - n] * L**n
        for i in range(min(n, 8) + 1):
            if i == 0:
                coef = PP([1])
            else:
                coef = D[8 - i] * L ** (i - 1)
            for j1 in range(n - i + 1):
                k = n - i - j1
                if k < n and j1 < n:
                    r0 -= coef * m[k] * m[j1]
        m.append(r0 / 2)
    mf = sum(c[12 - i] * m[i] * L ** (12 - i) for i in range(13))
    print(
        "chart, degree f and g, gcd", chart.__name__, y.degree(), mf.degree(), y.gcd(mf)
    )
    if chart != map_chart:
        assert not y.gcd(mf).degree()
        return
    assert y.gcd(mf).degree() == 1 and mf(z[0]) == 0
    a = z[0]
    b = N0(a) / L(a)
    k = (M - 3 * a) / 2
    g = c[5] + k
    print("B", b, "sup", g)
    assert b == z[1] and g == Q(30198135526381562, 7032126758942973)


def beta0(z):
    return beta_chart(z[:26] + z[27:] + [D(0)])


def alpha0(z):
    return alpha_chart(z[:26] + z[27:])


def witness(y):
    z = v0(y)
    D0, M, _H, _F, _beta, _E = source(z)
    Y = map_chart(z)
    A, B = D0[6], D0[5]
    k, ell, _chi, _H0, L, h, a, _K0 = upper(Y, A, B)
    J = L + a
    U = X**4 + (A - k) * X**2 + (B - ell) * X
    dirs = [J * U, J * X**2, J * X, X**2, X, J]
    assert not any(res(Y * f, M**2) for f in dirs + [X**0])
    assert res(Y, M) == z[17] * h
    G = MM([[2 * res(Y * U0 * U1, M**3).x for U0 in dirs] for U1 in dirs])
    phi = res(Y * J, M)
    # normalized w derivative phi at t=0, actual M differs by constant, g_w=0
    assert G.det() == -3001841856 and h == 1 and not phi
    print("h", h, "eta", res(Y, M), "gdet", G.det(), "phi_w", phi)
    print("q", A - 2 * k, B - 2 * ell)
    ep = D(0, 1)
    z[26] = ep
    dot = map_chart(z).y
    z[26] = D(0)
    c, _ = con(y)
    val = sum(c[j] * dot[j] for j in range(31))
    print("con eps", val)
    assert val


def degseed(z):
    def mat(a, slots):
        Y = map_chart(a)
        return [Y[k] for k in slots]

    d31 = jac(lambda a: mat(a, order), z)
    d30 = jac(
        lambda a: mat(a[:26] + [D(0)] + a[26:], [i for i in order if i != 15]),
        z[:26] + z[27:],
    )
    return d31, d30


z = seed(0)[:26] + [0] + seed(0)[26:]

check_one(seed(0)[:26] + [2] + seed(0)[26:])
for ff in (map_chart, beta0, alpha0):
    unique(z, ff)
q = z.copy()
q[20] = -9
delta = map_chart(v0(z)) - map_chart(v0(q))
assert delta.x.degree() == 9
for k, z0 in enumerate((z, q)):
    a0, b0 = degseed(z0)
    witness(z0)
    assert a0 == [-273349363386741573888, 252367622116657742592][k]
    assert b0 == [78553319340868035300864, 73605706555591081857024][k]
    print("Jacobian, Y15 cofactor", a0, b0)
print("c pole, separation, two low-target signs OK")
