"""Two real hyperplane tests, evaluated via fixed-grid rational intervals.
Only the Python standard library. No project imports.
"""

import math
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("asserts must stay enabled")
BITS = 248
SCALE = 1 << BITS


class I:
    __slots__ = ("hi", "lo")

    def __init__(self, l, h):
        self.lo = l
        self.hi = h

    def __neg__(a):
        return I(-a.hi, -a.lo)

    def __add__(a, b):
        if isinstance(b, J):
            return NotImplemented
        b = Ival(b)
        return I(a.lo + b.lo, a.hi + b.hi)

    __radd__ = __add__

    def __sub__(a, b):
        return a + -b

    def __rsub__(a, b):
        return -a + b

    def __mul__(a, b):
        if isinstance(b, J):
            return NotImplemented
        if isinstance(b, int):
            return I(a.lo * b, a.hi * b) if b >= 0 else I(a.hi * b, a.lo * b)
        b = Ival(b)
        v = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
        return I(min(v) // SCALE, -(-max(v) // SCALE))

    __rmul__ = __mul__

    def invert(a):
        assert a.lo > 0 or a.hi < 0
        return I(SCALE * SCALE // a.hi, -(-SCALE * SCALE // a.lo))

    def __truediv__(a, b):
        if isinstance(b, J):
            return NotImplemented
        return a * Ival(b).invert()

    def __rtruediv__(a, b):
        return b * a.invert()

    def __pow__(a, m):
        if m < 0:
            return a.invert() ** (-m)
        if m == 0:
            return Ival(1)
        y = a ** (m // 2) if m > 1 else None
        return a if m == 1 else y * y if m % 2 == 0 else y * y * a

    def mid(a):
        return F(a.lo + a.hi, 2 * SCALE)

    def mag(a):
        return F(max(abs(a.lo), abs(a.hi)), SCALE)

    def pos(a):
        return a.lo > 0

    def neg(a):
        return a.hi < 0

    def nz(a):
        return a.pos() or a.neg()


def Ival(x):
    if isinstance(x, I):
        return x
    if isinstance(x, int):
        return I(x * SCALE, x * SCALE)
    assert isinstance(x, F)
    q = F(x) * SCALE
    return I(math.floor(q), math.ceil(q))


# Eight solution coordinates at most, plus one reserved first jet.
NVAR = 9


class J:
    __slots__ = ("d", "v")

    def __init__(self, v, d=None):
        self.v = Ival(v)
        self.d = d if d is not None else [Ival(0)] * NVAR

    def __neg__(a):
        return J(-a.v, [-x for x in a.d])

    def __add__(a, b):
        if not isinstance(b, J):
            return J(a.v + b, a.d)
        return J(a.v + b.v, [x + y for x, y in zip(a.d, b.d)])

    __radd__ = __add__

    def __sub__(a, b):
        return a + -b

    def __rsub__(a, b):
        return -a + b

    def __mul__(a, b):
        if not isinstance(b, J):
            return J(a.v * b, [x * b for x in a.d])
        return J(a.v * b.v, [x * b.v + y * a.v for x, y in zip(a.d, b.d)])

    __rmul__ = __mul__

    def invert(a):
        u = a.v.invert()
        m = -(u * u)
        return J(u, [x * m for x in a.d])

    def __truediv__(a, b):
        return a * (b.invert() if isinstance(b, J) else Ival(b).invert())

    def __rtruediv__(a, b):
        return a.invert() * b

    def __pow__(a, m):
        if m == 0:
            return J(1)
        u = a.v ** (m - 1) * m
        return J(a.v**m, [x * u for x in a.d])


def var(x, i):
    return J(x, [Ival(int(i == j)) for j in range(NVAR)])


def det2(p, q):
    return p[0] * q[1] - p[1] * q[0]


def X(i):
    return [0] * i + [1]


def plus(*p):
    return [sum(f[i] for f in p if i < len(f)) for i in range(max(map(len, p)))]


def sc(c, p):
    return [c * a for a in p]


def mul(*p, n=None):
    out = p[0]
    for f in p[1:]:
        m = len(f) + len(out) - 1
        if n is not None:
            m = min(n, m)
        z = [0] * m
        for i, a in enumerate(out[:m]):
            if type(a) is int and a == 0:
                continue
            for j, b in enumerate(f[: m - i]):
                if type(b) is int and b == 0:
                    continue
                z[i + j] += a * b
        out = z
    return out


def power(A, j):
    if j == 0:
        return [1]
    if j == 1:
        return A
    h = power(A, j // 2)
    return mul(h, h) if j % 2 == 0 else mul(h, h, A)


def divmod1(A, B):
    """Euclidean division by a monic polynomial in ascending powers."""
    R = A[:]
    q = [0] * (len(A) - len(B) + 1)
    for i in reversed(range(len(q))):
        a = R[i + len(B) - 1]
        q[i] = a
        for j, b in enumerate(B[:-1]):
            R[i + j] -= a * b
    return (q, R[: len(B) - 1])


def prod_at(A, B, j):
    return sum(
        A[i] * B[j - i] for i in range(max(0, j - len(B) + 1), min(j + 1, len(A)))
    )


def ratio(A, B, n):
    """Ratio A/B in increasing drops, A[0]=B[0]=1."""
    q = [1]
    for i in range(1, n + 1):
        q.append(
            (A[i] if i < len(A) else 0)
            - sum(B[j] * q[i - j] for j in range(1, min(i + 1, len(B))))
        )
    return q


def sqrt1(A, n):
    q = [1]
    for i in range(1, n + 1):
        q.append(
            ((A[i] if i < len(A) else 0) - sum((q[j] * q[i - j] for j in range(1, i))))
            * F(1, 2)
        )
    return q


def root2(A, r, n):
    for i in range(r):
        A = sqrt1(A, n)
    return A


def shifted(f, t, n):
    """Top n+1 slots of f(X+t), in decreasing degree."""
    pw = [1]
    for _ in range(min(len(f), n)):
        pw.append(pw[-1] * t)
    return [
        sum(f[j] * math.comb(len(f) - 1 - j, i - j) * pw[i - j] for j in range(i + 1))
        for i in range(min(n + 1, len(f)))
    ]


def g7(Y, d, e, c, a, l):
    """LOG-CONE/MARK/PAIR-44. Y indexed by drop, all polynomials in ascending powers."""
    u = (Y[2] - 3 * d) / 4
    v = (Y[3] - 3 * e) / 4
    w = u * v + (Y[5] - Y[2] * Y[3] + 3 * d * e) / 4
    U = u - 2 * d
    D = v - 2 * e
    h = w - u * e - v * d + 2 * d * e
    L = [0, e, d, 0, 1]
    W = [c] + L[1:]
    psi = [0, v - e, u - d, 0, 1]
    Z = root2(ratio(Y, power(L[::-1], 3), 17), 2, 17)
    S = sqrt1(ratio(Y, W[::-1], 29), 29)
    eta = Z[9] / h
    R1 = prod_at(Z, L[::-1], 13)
    R2 = prod_at(Z, power(L[::-1], 2), 17)
    f1 = eta**2 - eta * c + 3 * c * c / 8 + 2 * R1 / h
    f2 = -(eta**3) + eta**2 * c - eta * c * c / 8 - c**3 / 8 + 2 * R2 / h
    H = plus([0] + Z[:8][::-1], sc(-eta, psi))
    G = plus(S[:21][::-1], sc(-S[21] / h, psi))
    n = 2 * eta - c / 2
    a0 = c - n
    rem = plus(G, sc(-1, mul(H, H, [n] + L[1:])))
    m = rem[12]
    rem = plus(rem, sc(-m, mul(H, L)))
    px, py = (rem[10], rem[9])
    rem = plus(rem, sc(-1, mul(H, [0, py, px])))
    rr = plus(rem, sc(-rem[8], H))[:7]
    i, j = (rr[6], rr[5])
    q3 = D * i + U * j
    low = plus(
        mul([n] + L[1:], rr),
        sc(-1, mul(H, [0, j, i])),
        sc(-m / 2, mul(L, [0, py, px])),
        sc(-m * m / 4, mul(L, L)),
    )
    red = plus(low, sc(-low[8], H))
    B1, B2 = (red[6], red[5])
    B3 = red[3] - e * B1 - d * B2
    xx = B1 + a * px / 2 - a * a * U / 4 + (l + a / l) * i
    yy = B2 + a * py / 2 - a * a * D / 4 + (l + a / l) * j
    zz = B3 + l * q3 + (px * j + py * i) / l + 2 * i * j / (l * l) - a * a * h / 4
    Phi = prod_at(S, W[::-1], 25)
    tau = 2 * Phi / (h * a0)
    r3 = ratio(mul(W, H, H, H)[::-1], S, 13)
    A2, A3, A5 = [2 * prod_at(S, W[::-1], 24 + q) - tau * r3[8 + q] for q in [2, 3, 5]]
    rho = (A5 + (u - d) * A3 + (v - e) * A2) / h
    hq = U * j - D * i
    wx = i - q3 * U / h
    wy = j - q3 * D / h
    plane = h * ((rho * U - A2) * wy - (rho * D - A3) * wx) / hq
    return ([f1, f2, xx, yy, zz, plane], locals())


def g8(N, k):
    """DOUBLE-CROSSING sections 2 and 10. Divide N-R^8 by 4R^4 and expand in R."""
    R = root2(N, 3, 7)[::-1]
    S = plus(N[::-1], sc(-1, power(R, 8)))
    Q, _ = divmod1(S[:49], power(R, 4))
    Q = sc(F(1, 4), Q)
    Q, C = divmod1(Q, R)
    A, B = divmod1(Q, R)
    D, E = divmod1(mul(A, A), R)
    DB, _ = divmod1(mul(A, B), R)
    DD, _ = divmod1(mul(A, D), R)

    def bar(P, j):
        return A[6] * (P[j] if len(P) > j else 0) - (P[6] if len(P) > 6 else 0) * A[j]

    def pi(P):
        return bar(P, 5)

    r = pi(B) / pi(D)
    X0 = plus(B, sc(-r, D), sc(-B[6] / A[6], A))
    kap = X0[4]
    t = X0[3] / kap
    tau = (bar(D, 3) - t * bar(D, 4)) / pi(D)

    def sig(P):
        return bar(P, 3) - t * bar(P, 4) - tau * pi(P)

    Delta = sig(DB) - r * sig(DD)
    Lambda = sig(DD) / Delta
    rk = (
        3
        * (8 * k * k - 8 * k + 1)
        * (32 * k * k - 16 * k + 1)
        / (32 * k * (6 * k - 1) * (2 * k - 1) ** 2)
    )
    ub = -(16 * k * k + 16 * k - 3) / (8 * k * k + 4 * k - 1)
    ud = (
        (8 * k * k - 8 * k + 1)
        * (512 * k**4 + 256 * k**3 - 416 * k * k + 112 * k - 1)
        / (32 * k * (2 * k - 1) ** 3 * (8 * k * k + 4 * k - 1))
    )
    plane = sig(C) - r * sig(E) + ub * sig(DB) + ud * sig(DD)

    def column(j):
        b = divmod1(mul(A, X(j)), R)[1]
        return (pi(b), sig(b))

    guard = det2(column(1), column(2))
    return ([rk - r, plane], locals())


def inv(M):
    n = len(M)
    A = [row + [F(i == j) for j in range(n)] for i, row in enumerate(M)]
    for i in range(n):
        k = max(range(i, n), key=lambda j: abs(A[j][i]))
        A[i], A[k] = (A[k], A[i])
        t = A[i][i]
        assert t
        A[i] = [x / t for x in A[i]]
        for j in range(n):
            if i != j:
                t = A[j][i]
                A[j] = [x - t * y for x, y in zip(A[j], A[i])]
    return [z[n:] for z in A]


def norm(m):
    return max(sum(x.mag() for x in row) for row in m)


def matmul(A, B):
    return [[sum((y * x for x, y in zip(row, col))) for col in zip(*B)] for row in A]


def det(A):
    a = [r[:] for r in A]
    n = len(a)
    d = Ival(1)
    for i in range(n):
        k = max(range(i, n), key=lambda j: abs(a[j][i].mid()))
        if k != i:
            a[k], a[i] = (a[i], a[k])
            d = -d
        t = a[i][i]
        assert t.nz()
        d = d * t
        for j in range(i + 1, n):
            f = a[j][i] / t
            for l in range(i + 1, n):
                a[j][l] -= a[i][l] * f
    assert d.nz()
    return d


def sub(A, R, C):
    return [[A[i][j] for j in C] for i in R]


def decimal_int(x, digits):
    sign = "-" if x < 0 else ""
    whole, part = divmod(abs(x), 10**digits)
    return f"{sign}{whole}.{part:0{digits}d}"


def guard(x, name, positive=False, digits=6):
    """Strict decimal bounds from integer division on the endpoints."""
    b = x.v if isinstance(x, J) else x
    if positive:
        assert b.pos(), name
    assert b.nz(), name
    q = 10**digits
    lo = (b.lo * q - 1) // SCALE
    hi = -((-b.hi * q - 1) // SCALE)
    print(name, f"({decimal_int(lo, digits)}, {decimal_int(hi, digits)})")


def scalar(t):
    return t.v if isinstance(t, J) else Ival(t)


def series(A, B, q):
    """Laurent division A/B, monic B and requested lowest exponent q."""
    m = len(A) - len(B)
    v = {}
    for i in range(m, q - 1, -1):
        v[i] = A[i + len(B) - 1] - sum(
            B[j] * v[i + len(B) - 1 - j]
            for j in range(len(B) - 1)
            if i + len(B) - 1 - j in v
        )
    return v


def series_pol(v):
    return [v[i] for i in range(max(v) + 1)]


def order1(y):
    return [J(scalar(c)) for c in y]


def linsolve(m, r):
    tmp = [row + [w] for row, w in zip(m, r)]
    n = len(m)
    for i in range(n):
        k = max(range(i, n), key=lambda j: abs(tmp[j][i].mid()))
        tmp[i], tmp[k] = (tmp[k], tmp[i])
        inv = tmp[i][i].invert()
        tmp[i] = [inv * x for x in tmp[i]]
        for j in range(n):
            if i != j:
                t = tmp[j][i]
                tmp[j] = [x - t * y for x, y in zip(tmp[j], tmp[i])]
    return [row[n] for row in tmp]


def speed(M, data, y0):
    """Fixed target first jet from LOG-CONE-44 (9) and LOG-PAIR-44 equations (4),(9)."""
    Y = [0] * 15 + order1(y0[::-1])

    def at(name):
        return scalar(data[name])

    eps = var(0, 8)
    t = at("tau")
    z = eps / t
    W, H, G = [order1(data[key]) for key in ("W", "H", "G")]
    S = order1(data["S"])
    wh = ratio(S, W[::-1], 16)
    hh = mul(H, H)
    dg = sc(F(1, 2), plus(sc(-1, hh), sc(hh[8] - wh[8], H), [-wh[16]]))
    gg = plus(G, sc(eps, dg))
    PP = series_pol(series(mul(Y, H), mul(gg, gg), 0))
    FF = series(Y, gg, -1)
    fp = series_pol(FF)
    B = plus(gg, sc(-1, mul(H, PP)))
    C = plus(mul(fp, H), sc(-1, mul(gg, PP)))

    def ell(f):
        return series(mul(H, f), gg, -1)[-1]

    tau = -FF[-1] / (ell(B) + z * ell(C[:19]))
    assert not (tau.v - t).nz()
    Q = series(plus(Y, sc(tau, mul(H, B)), sc(eps, mul(H, C))), gg, -5)
    assert all(not (Q[-j].v - at("A" + str(j))).nz() for j in (2, 3, 5))
    A2, A3, A5 = (Q[-2], Q[-3], Q[-5])
    rho = (A5 + (at("u") - at("d")) * A3 + (at("v") - at("e")) * A2) / at("h")
    ellmid = (
        ((rho * at("U") - A2) * at("wy") - (rho * at("D") - A3) * at("wx"))
        * at("h")
        / at("hq")
    )
    assert not ellmid.v.nz()
    m1, m2 = (at("i") / at("l"), at("j") / at("l"))
    x1, x2 = (at("px"), at("py"))
    r1 = at("a0") / at("l") - F(1, 2)
    r2 = 1 - at("a0") / at("l")
    dm1 = -(r2 * x1 + (r2 - r1) * m1) / at("l")
    dm2 = -(r2 * x2 + (r2 - r1) * m2) / at("l")
    side = [Ival(0)] * 2 + [
        at("a") * dm1,
        at("a") * dm2,
        (x1 + 2 * m1) * dm2 + (x2 + 2 * m2) * dm1,
    ]
    foot = linsolve(sub(M, range(5), range(5)), [-v for v in side])
    dot = t * (ellmid.d[8] + sum((u * v for u, v in zip(M[5], foot))))
    guard(dot, "seven actual dot ell")
    guard(foot[0], "moving d per epsilon")
    return dot


# The same rational D in each evaluation, arranged by decreasing degree.
D = [1, 0] + [
    F(i, 1000) for i in [-131, 704, 928, 558, 401, 410, 2305, 459, -3633, 3317, 2693]
]
# Common denominator 2^248
centers = {
    "two": [
        -426647057589855652899231149251611658161423142227740424234614209285008179518,
        256463073011360825405751612768937292658136657603694227120914236522409768589,
        84017154481825187844655589953184184398882977634786238300592441339050986490,
        -1135874322886477749399506748661162358628777326585755076517560136247679034446,
        427202366868834678163049261096554935723642951195938036245801223299747478445,
        310456503223398852516146603614587543375563343922166980686901641261931345,
        -579112931468290674226179540810262888504545233879032959501232861614107006,
        36161584436888180362850467801354855570165234322799475150091299593900610811,
    ],
    "one44": [
        -80606290584848774398167519389232277922237027207249160727724957594548520722,
        33742667476052430221465741746445145112562560109591483793718859849939750699,
    ],
    "one32": [
        -419456431508451538871682025693915035193461102890517829103166993797477997870,
        260449107992753347960521950209612336962775596582451911295842609274760674947,
        78471182869956300576742407859208072834390785738767445588857681523133789528,
        -1150538449642911989048504179263496202758784045676971571751397534726550524468,
        455508379207980160297707484655612508483304103883914890649999640032477031059,
        21089240912837579964449416231941687724107999415892188442330553118552789,
        36160359645572421564970892544118559704167136958834454123783766821327636728,
    ],
}


def system(q, mode):
    """Variables (d,e,c,a,lambda,t,u,k) for two, (v,k) for one44, and (d,e,c,a,lambda,t,k) for one32."""
    args = [var(v, j) for j, v in enumerate(q)]
    k = args[-1]
    f = []
    y = None
    g = None
    if mode == "one44":
        v = args[0]
        sh = -44 * v / 56
        n = mul(shifted(D, sh, 25), shifted(X(44)[::-1], v + sh, 25), n=26)
    else:
        t = args[5]
        u = args[6] if mode == "two" else J(0)
        sh = -32 * t / 44
        y = mul(shifted(D, sh, 29), shifted(X(32)[::-1], t + sh, 29), n=30)
        f, g = g7(y, *args[:5])
        if mode == "one32":
            f = f[:5]
        sh = -(32 * t + 44 * u) / 56
        n = mul(
            shifted(D, sh, 25),
            shifted(D, u + sh, 25),
            shifted(X(32)[::-1], t + u + sh, 25),
            n=26,
        )
    w, r = g8(n + [0] * 31, k)
    v = f + w
    return ([l.v for l in v], [l.d[: len(q)] for l in v], y, g, r)


def certify(mode):
    """Check the constant inverse iteration in a dyadic cube with radius 2^-100."""
    q = [I(x, x) for x in centers[mode]]
    n = len(q)
    print("Case", mode)
    V, M, *_ = system(q, mode)
    A = inv([[z.mid() for z in row] for row in M])
    for i, b in enumerate(q):
        guard(b, "center " + str(i), digits=18)
    rad = 1 << (BITS - 100)
    box = [I(t.lo - rad, t.hi + rad) for t in q]
    _, J0, y, g, r = system(box, mode)
    z = matmul(A, [[v] for v in V])
    K = matmul(A, J0)
    defect = norm(
        [[v - int(i == j) for j, v in enumerate(row)] for i, row in enumerate(K)]
    )
    assert norm(z) < F(1, 2**180)
    assert defect < F(1, 2**60)
    print("radius 2^-100, displacement < 2^-180, derivative defect < 2^-60")
    guard(det(sub(J0, [n - 2, n - 1], [n - 2, n - 1])), "two determinant")
    guard(det(J0), "full determinant")
    if y:
        guard(det(sub(J0, range(5), range(5))), "five determinant")
        guard(box[5], "translation t")
        if mode == "two":
            guard(det(sub(J0, range(6), range(6))), "six determinant t")
            guard(box[6], "translation u")
        else:
            g_orig = g
            value = g["plane"]
            guard(value, "unadjusted plane")
            correction = scalar(value) * 11 / (84 * box[5])
            guard(correction, "quartic correction")
            sh = -32 * box[5] / 44
            change = mul(shifted(D, sh, 1), shifted(X(4)[::-1], box[5] + sh, 1), n=2)
            y = y[:]
            y[28] += correction
            y[29] += correction * change[1]
            # Freeze all coefficients at the corrected target before differentiating.
            adjusted, g = g7(order1(y), *(var(t, i) for i, t in enumerate(box[:5])))
            Ja = [z.d[:5] for z in adjusted]
            assert all(
                not (Ja[i][j] - J0[i][j]).nz() for i in range(5) for j in range(5)
            )
            assert all(not (Ja[5][j] - g_orig["plane"].d[j]).nz() for j in range(5))
            J0 = Ja
            assert not g["plane"].v.nz()
        for key in ["h", "hq", "l", "Phi", "a0", "tau", "i", "j", "U", "D", "wx", "wy"]:
            guard(g[key], "seven " + key)
        guard(g["l"] ** 2 - g["a"], "seven separation")
        guard(det(sub(J0, [2, 3], [3, 4])), "seven vector mark determinant")
        eta = g["tau"] * (g["rho"] * g["U"] - g["A2"]) / g["wx"]
        guard(-eta / 2, "seven infinity a")
        guard(-2 * (g["tau"] * g["rho"] + eta * g["q3"] / g["h"]), "seven infinity b")
        speed(J0, g, y)
    for key in ["kap", "Delta", "guard"]:
        guard(r[key], "eight " + key)
    guard(r["A"][6], "eight A6")
    guard(r["k"], "eight k", True)
    guard(F(1, 8) - r["k"], "eight 1/8-k", True)
    guard(F(1, 3) - r["r"], "eight 1/3-r", True)
    guard(r["Lambda"] - F(1, 2), "eight Lambda-1/2", True)
    guard(r["rk"].d[n - 1], "eight positive r prime", True)
    assert not (r["Delta"] - r["A"][6] ** 2 * r["kap"]).v.nz()
    print("passed", mode)


if __name__ == "__main__":
    for case in centers:
        certify(case)
