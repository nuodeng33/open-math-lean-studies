"""Uniform multiplier, ordinary power coefficients and Arb derivative enclosures.

The seeds are proposals only. All comparisons are strict ball checks.
Coefficient lists are in DESCENDING degree, including initial padding.
"""

from math import comb

from flint import arb as Ball
from flint import arb_mat as Matrix
from flint import arb_series as Jet
from flint import ctx

if not __debug__:
    raise RuntimeError("enable assertions")
ctx.prec = 480
ctx.cap = 2
DCO = [-131, 704, 928, 558, 401, 410, 2305, 459, -3633, 3317, 2693]
DSTAR = [Jet([1]), Jet([0])] + [Jet([Ball(n) / 1000]) for n in DCO]


def add(a, b, c=1, i=0):
    t = list(a)
    for j in range(min(len(t) - i, len(b))):
        t[i + j] += c * b[j]
    return t


def mul(a, b, n=None):
    if n is None:
        n = len(a) + len(b) - 1
    t = [0] * n
    for i, x in enumerate(a):
        for j in range(min(n - i, len(b))):
            t[i + j] += x * b[j]
    return t


def powr(a, p, q, n):
    # powers of unit series
    b = [Jet([1])]
    for i in range(1, n):
        b.append(
            sum(
                ((q + p) * j - i * q) * a[j] * b[i - j]
                for j in range(1, min(i + 1, len(a)))
            )
            / (q * i)
        )
    return b


def quotient(a, b, n):
    assert len(a) >= n
    p = list(a)
    for i in range(n):
        for j in range(1, min(len(b), n - i)):
            p[i + j] -= p[i] * b[j]
    return p[:n]


def loc44(Y, d, e, c, a, lam, more=False):
    position = lam
    # descending X
    L = [1, 0, d, e, 0]
    W = L[:4] + [c]
    Z = mul(powr(Y, 1, 4, 18), powr(L, -3, 4, 18), 18)
    u, v, w = Z[2], Z[3], Z[5]
    U, D = u - 2 * d, v - 2 * e
    h = w - u * e - v * d + 2 * d * e
    ps = [1, 0, u - d, v - e, 0]
    eta = Z[9] / h
    H = add(Z[:8] + [0], ps, -eta, 4)
    R = mul(Z, L, 18)
    f1 = eta**2 - eta * c + 3 * c**2 / 8 + 2 * R[13] / h
    f2 = -(eta**3) + eta**2 * c - eta * c**2 / 8 - c**3 / 8 + 2 * mul(R, L, 18)[17] / h
    S = mul(powr(Y, 1, 2, 30), powr(W, -1, 2, 30), 30)
    G = add(S[:21], ps, -S[21] / h, 16)
    n = 2 * eta - c / 2
    hh = mul(H, H)
    B = add(G, mul(hh, L[:4] + [n]), -1)
    t = B[8]
    B = add(B, mul(H, L), -t, 8)
    x, y = B[10:12]
    B = add(add(B, H, -x, 10), H, -y, 11)
    B = add(B, H, -B[12], 12)
    i, j = B[14:16]
    q3 = D * i + U * j
    b = mul(L[:4] + [n], B[14:])
    b = add(add(b, H, -i), H, -j, 1)
    b = add(add(b, mul(L, [x, y]), -t / 2, 4), mul(L, L), -t * t / 4, 2)
    b = add(b, H, -b[2], 2)
    b1, b2 = b[4:6]
    b3 = b[7] - e * b1 - d * b2
    ma = b1 + a * x / 2 - a * a * U / 4 + (position + a / position) * i
    mb = b2 + a * y / 2 - a * a * D / 4 + (position + a / position) * j
    mc = (
        b3
        + position * q3
        + (x * j + y * i) / position
        + 2 * i * j / (position * position)
        - a * a * h / 4
    )
    ws = mul(W, S, 30)
    Phi = ws[25]
    tau = 2 * Phi / (h * (c - n))
    V = quotient(mul(W, mul(H, hh)), S, 14)
    A2, A3, A5 = (2 * ws[24 + j] - tau * V[8 + j] for j in (2, 3, 5))
    rho = (A5 + (u - d) * A3 + (v - e) * A2) / h
    nu1, nu2 = rho * U - A2, rho * D - A3
    det = U * j - D * i
    lnum = nu1 * (h * j - q3 * D) - nu2 * (h * i - q3 * U)
    return ([f1, f2, ma, mb, mc, lnum / det], [h, det, Phi, c - n, position]) + (
        (locals(),) if more else ()
    )


def shift(D, s):
    n = len(D) - 1
    return [
        sum(D[j] * comb(n - j, i - j) * s ** (i - j) for j in range(i + 1))
        for i in range(n + 1)
    ]


def yt(D, t):
    return mul(
        shift(D, -8 * t / 11), [comb(32, i) * (3 * t / 11) ** i for i in range(33)], 30
    )


def nt(D, t, u):
    c = -(32 * t + 44 * u) / 56
    return mul(
        mul(shift(D, c), shift(D, c + u)),
        [comb(32, i) * (t + u + c) ** i for i in range(33)],
        29,
    )


def n1(D, t):
    return mul(
        shift(D, -11 * t / 14), [comb(44, i) * (3 * t / 14) ** i for i in range(45)], 29
    )


def down(N, R, n):
    q = quotient(N, R, n)
    r = add(N, mul(q, R), -1)
    return q, r[n:]


def locN(N, k):
    # Divide N by R^6,R^5,R^4 in turn after subtracting R^8.
    # Pad D only once E has been found by long division.
    R = powr(N, 1, 8, 8)
    R2 = mul(R, R)
    R4 = mul(R2, R2)
    R8 = mul(R4, R4)
    a = add(list(N) + [0] * (57 - len(N)), R8, -1)
    A, rest = down(a[8:], mul(R4, R2), 7)
    B, rest = down(rest, mul(R4, R), 7)
    C = quotient(rest, R4, 7)
    A, B, C = ([e / 4 for e in a] for a in [A, B, C])
    D, E = down(mul(A, A), R, 6)
    D = [0] + D
    DB = [0] + quotient(mul(A, B), R, 6)
    DD = [0] + quotient(mul(A, D), R, 6)
    r = (
        3
        * (8 * k * k - 8 * k + 1)
        * (32 * k * k - 16 * k + 1)
        / (32 * k * (6 * k - 1) * (2 * k - 1) ** 2)
    )
    u = -(16 * k * k + 16 * k - 3) / (8 * k * k + 4 * k - 1)
    v = (
        (8 * k * k - 8 * k + 1)
        * (512 * k**4 + 256 * k**3 - 416 * k * k + 112 * k - 1)
        / (32 * k * (2 * k - 1) ** 3 * (8 * k * k + 4 * k - 1))
    )
    h = add(add(B, A, -B[0] / A[0]), D, -r)
    kap = h[2]
    t = h[3] / kap
    lam = (DD[3] - t * DD[2]) / (A[0] * kap)

    def sig(Z):
        f = add(Z, A, -Z[0] / A[0])
        f = add(f, D, -f[1] / D[1])
        return f[3] - t * f[2]

    pc = sig(add(add(add(C, E, -r), DB, u), DD, v))

    def last(rem):
        return rem[1] - rem[0] * A[1] / A[0]

    _, AX = down(A + [0], R, 1)
    _, AS = down(A + [0, 0], R, 2)
    rank = last(AX) * sig(AS) - last(AS) * sig(AX)
    return [h[1], pc], [A[0], kap, lam, r, k, rank]


def stage(x):
    f, g = loc44(yt(DSTAR, x[5]), *x[:5])
    s, t = locN(nt(DSTAR, *x[5:7]), x[7])
    return f + s, g + t


def single(x):
    return locN(n1(DSTAR, x[0]), x[1])


def direct(x):
    f, g = loc44(yt(DSTAR, x[5]), *x[:5])
    s, t = locN(nt(DSTAR, x[5], Jet([0])), x[6])
    # Correct the first lifting equation by the quotient's quartic.
    return f[:5] + s, g + t + [x[5], f[5], 11 * f[5] / (84 * x[5])]


def speed_center(Y, foot):
    _, _, data = loc44(Y, *foot, more=True)

    def get(*keys):
        return tuple(data[k] for k in keys)

    (
        S,
        H,
        W,
        h,
        q3,
        i,
        j,
        det,
        rho,
        U,
        D,
        u,
        v,
        d,
        e,
        c,
        n,
        x,
        y,
        a,
        position,
        _phi,
        tau,
    ) = get(
        "S",
        "H",
        "W",
        "h",
        "q3",
        "i",
        "j",
        "det",
        "rho",
        "U",
        "D",
        "u",
        "v",
        "d",
        "e",
        "c",
        "n",
        "x",
        "y",
        "a",
        "position",
        "Phi",
        "tau",
    )
    alpha = tau * (rho * U - data["A2"]) / (i - q3 * U / h)
    a_inf = -alpha / 2
    b_inf = -2 * (tau * rho + alpha * q3 / h)
    assert data["lnum"][0].contains(0)
    for value in (det, a_inf, b_inf, position * position - a):
        nonzero(value[0])
    print("reciprocal second mark", a_inf[0].str(12), b_inf[0].str(12))
    # Freeze (d,e,c-flat), differentiate at fixed lambda, a
    r1 = (c - n) / position - Jet([1]) / 2
    r2 = 1 - (c - n) / position
    dm1 = -(r2 * x + (r2 - r1) * i / position) / position
    dm2 = -(r2 * y + (r2 - r1) * j / position) / position
    side = [
        Jet([0]),
        Jet([0]),
        a * dm1,
        a * dm2,
        (x + 2 * i / position) * dm2 + (y + 2 * j / position) * dm1,
    ]
    jac = Matrix(
        [
            [
                z[1]
                for z in loc44(
                    Y, *[q + Jet([0, int(col == t)]) for t, q in enumerate(foot)]
                )[0]
            ]
            for col in range(5)
        ]
    ).transpose()
    nonzero(Matrix([row[3:5] for row in jac.tolist()[2:4]]).det())
    local_j = Matrix([row for row in jac.tolist()[:5]])
    velo = local_j.solve(Matrix([[-z[0]] for z in side]))
    moving = sum(w * v for w, v in zip(jac.tolist()[5], velo.entries(), strict=True))
    G, hh = get("G", "hh")
    wr = quotient(mul(W, mul(H, hh)), S, 14)
    jy = quotient(mul(hh, Y), mul(G, G), 26)
    # H^2 Y/G^2 has degree 20, G and Y are descending.
    vh = quotient(mul(W, mul(H, mul(hh, hh))), mul(S, S), 10)
    assert (jy[21] - 2 * S[21])[0].contains(0)
    assert (vh[5] - h)[0].contains(0)
    assert (wr[9] - h * (c - n))[0].contains(0)
    dtau = 3 * (jy[21] - tau * vh[5]) / (2 * h * (c - n))
    B2, B3, B5 = (
        3 * (jy[20 + k] - tau * vh[4 + k]) / 2 - dtau * wr[8 + k] for k in [2, 3, 5]
    )
    dr = (B5 + (u - d) * B3 + (v - e) * B2) / h
    cont = ((dr * U - B2) * (h * j - q3 * D) - (dr * D - B3) * (h * i - q3 * U)) / det
    print(
        "fixed contribution",
        (tau * cont)[0].str(14),
        "moving",
        (tau * moving)[0].str(14),
    )
    total = (tau * (moving + cont))[0]
    print("total", total.str(14))
    nonzero(total)


def evaluate(fn, x):
    def col(j):
        return fn([Jet([v, int(j == i)]) for i, v in enumerate(x)])

    f, g = col(0)
    J = Matrix([[t[1] for t in col(j)[0]] for j in range(len(x))]).transpose()
    return Matrix([[t[0]] for t in f]), J, [y[0] for y in g]


def norm(A):
    return max(sum(abs(x).abs_upper() for x in row) for row in A.tolist())


def nonzero(x):
    assert x.is_finite() and not x.contains(0), x


def certify(fn, seed, blocks):
    print(fn.__name__)
    x = [Ball(s) for s in seed.split()]
    n = len(x)
    for _ in range(4):
        f, J, _ = evaluate(fn, x)
        x = [(a - b).mid() for a, b in zip(x, J.solve(f).entries(), strict=True)]
    f, J, _ = evaluate(fn, x)
    L = Matrix([[z.mid() for z in row] for row in J.inv().tolist()])
    box = [z + Ball(0, Ball(2) ** -100) for z in x]
    _, Jb, g = evaluate(fn, box)
    I = Matrix([[int(a == b) for a in range(n)] for b in range(n)])
    deformation = norm(I - L * Jb)
    shift_size = norm(L * f)
    assert deformation < Ball(2) ** -40 and shift_size < Ball(2) ** -180
    print("displacement < 2^-180, derivative norm < 2^-40, radius 2^-100")
    print("roots", *[v.str(13) for v in box])
    for a, b in blocks:
        m = Matrix([row[a:b] for row in Jb.tolist()[a:b]])
        nonzero(m.det())
        print("block", a, b, "det", m.det().str(12))
    if fn != single:
        par = [Jet([v]) for v in box]
        Y = yt(DSTAR, par[5])
        if fn == direct:
            Y[28] += Jet([g[-1]])
            Y[29] -= Jet([g[-1]]) * 84 * par[5] / 11
        speed_center(Y, par[:5])
        print("h,det,Phi,a0,lambda", *[v.str(10) for v in g[:5]])
        for v in g[:5]:
            nonzero(v)
        g = g[5:]
    for v in (g[0], g[1], g[5]):
        nonzero(v)
    assert g[2] > Ball(1) / 2 and 3 * g[3] < 1 and 0 < g[4] < Ball(1) / 10
    print("A6,kappa,lambda,r,k,fifth det", *[v.str(10) for v in g[:6]])
    if fn == direct:
        for v in g[6:]:
            nonzero(v)
        print("t,plane,quartic", *[v.str(12) for v in g[6:]])


if __name__ == "__main__":
    certify(
        stage,
        "-0.9432565511375639 0.5670037316309977 0.18575009475186385 -2.5112581401219454 0.9444842617381003 0.000686375600861218 -0.0012803371234810193 0.07994816983455914",
        [(0, 5), (0, 6), (6, 8)],
    )
    certify(single, "-0.17820915509546922 0.07460028513835305", [(0, 2)])
    certify(
        direct,
        "-0.9273590896705094 0.5758162935422495 0.1734887326675435 -2.5436784589397035 1.0070648681210763 0.000046625341240993235 0.0799454619934713",
        [(0, 5), (5, 7)],
    )
    print("PASS")
