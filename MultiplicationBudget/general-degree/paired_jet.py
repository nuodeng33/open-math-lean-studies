"""Direct real interval calculation for the two branches in DOUBLE-CROSSING.md."""

from fractions import Fraction as F

from flint import arb as B
from flint import arb_mat as M
from flint import arb_poly as P
from flint import ctx

ctx.prec = 550
if not __debug__:
    raise RuntimeError("enable assertions")
Z = B(0)
I = B(1)
x = P([0, 1])
R = x**7
A = x**6 + x**4 + x**3
H = R**2 + A
D, E = divmod(A * A, R)
r = I / 3
t0 = B(2)
Q = x**4 + t0 * x**3


def cubic(k):
    return ((192 * k - 296) * k + 112) * k - 9


def algebraic_k():
    lo, hi = F(11, 100), F(12, 100)
    assert cubic(lo) < 0 < cubic(hi)
    for _ in range(430):
        c = (lo + hi) / 2
        if cubic(c) < 0:
            lo = c
        else:
            hi = c
    return (B(lo.numerator) / lo.denominator).union(B(hi.numerator) / hi.denominator)


def shape(l, k):
    # l,k can be scalar balls or polynomials in h.
    m0 = k + l * l * (I / 2) - I / 8
    j0 = l * (I / 2 - k)
    omega = k * k + 2 * l * j0 - l * l - m0
    beta = 2 * (k * j0 - l * m0)
    return (
        [m0 + j0, l + k, l + I / 2, I, I],
        [m0 - j0, l - k, I / 2 - l, -I, I],
        omega,
        beta,
    )


def shape_inverse(P0, Q0):
    def val(f, j):
        return f[j] if 0 <= j <= 4 else Z

    mat = M([[val(f, i - j) for f in (Q0, P0) for j in range(3)] for i in range(1, 7)])
    return mat.inv()


def one_transfer(k):
    f, g, omega, _beta = shape(Z, k)
    inv = shape_inverse(f, g)

    def solve(u):
        a, b, c, d, e, j = (inv * M([[u[i]] for i in range(1, 7)])).entries()
        pp = P([a, b, c])
        qq = P([d, e, j])
        return (
            u[0] - g[0] * a - f[0] * d,
            (pp + qq) * (I / 2),
            (pp - qq) * (I / 2),
            pp,
            qq,
        )

    gamma, m2, j2, p2, q2 = solve(4 * x**6 - omega)
    z = I - j2[1]

    def row(u):
        w, m, j, p, q = solve(u)
        return (
            j[2],
            w / gamma,
            j[0] - k * j[2],
            m[0] + (I / 2 - m2[0]) * w / gamma,
            j[1],
            m[1],
            p,
            q,
        )

    ab, _, jb, _, _, mb, pb, qb = row(4 * x**5)
    ad, _, jd, _, _, md, pd, qd = row(-x * p2 * q2)
    assert (jd + r * jb).contains(0) and not jb.contains(0)
    a, m = r * ab + ad, r * mb + md
    assert a > 0 and m > 1
    terms = [
        row(u)
        for u in [
            4 * x**4,
            -p2 * q2,
            -x * (p2 * qb + pb * q2),
            -x * (p2 * qd + pd * q2),
            4 * x**2,
        ]
    ]

    def evaluate(X):
        K = (z * z * X + m - I) / (2 * a)
        p = K / (X - I)
        L2 = X * p
        ze = 2 * K * ab - mb
        U = [K * b - mi for _, b, _, mi, *_ in terms]
        V = [z * b + jt for _, b, _, _, jt, *_ in terms]
        U[1] += I - z * z * X
        V[2] += -(I - z) * ab + z * ze / (2 * p)
        V[3] += -(I - z) * ad - z * ze * r / (2 * p)
        return U, V, p, L2, ze, K

    return evaluate


def show(q):
    return float(q.mid())


def skeleton():
    ks = [I / 8, algebraic_k()]
    funcs = [one_transfer(k) for k in ks]
    ua = [f(B(2))[0] for f in funcs]
    # sigma(B_3) here means the coefficient of the third-order carry D_B.
    cc, dq = (
        M([[row[0], row[2]] for row in ua])
        .solve(M([[-row[1] + 2 * row[3]] for row in ua]))
        .entries()
    )
    kg = dq + 2 * r
    assert kg < 0
    B0 = r * D + kg * Q
    C0 = cc * x**3

    def dot(w):
        return cc * w[0] + w[1] + dq * w[2] - 2 * w[3]

    starts = []
    for k, f in zip(ks, funcs):

        def phi(X, f=f):
            _, V, _, _, _, K = f(B(X))
            return dot(V) * K

        g2, g3, g4 = phi(2), phi(3), phi(4)
        aa = (g4 - 2 * g3 + g2) / 2
        bb = g3 - g2 - 5 * aa
        dd = g2 - 4 * aa - 2 * bb
        disc = (bb * bb - 4 * aa * dd).sqrt()
        roots = [(-bb + disc) / (2 * aa), (-bb - disc) / (2 * aa)]
        (xi,) = [q for q in roots if q > 1]
        U, V, p, L2, ze, K = f(xi)
        ul = (
            3
            * (16 * k * k - 4 * k + 1)
            * (64 * k**3 - 24 * k * k + 8 * k - 1)
            * ((128 * k**3 - 80 * k * k + 16 * k) * (xi - 1) - xi)
            / (
                (2 * k - 1) ** 2
                * (8 * k * k + 4 * k - 1) ** 2
                * (64 * k * k - 24 * k + 3)
            )
        )
        assert not ul.contains(0) and K > 0 and L2 > 0 and p > 0
        assert 2 < xi < 3 and aa.abs_lower() > 0 and not f(B(2))[0][0].contains(0)
        assert dot(U).contains(0) and dot(V).contains(0)
        p = p.sqrt()
        L = L2.sqrt()
        zq = kg * ze / (2 * p)
        z = [Z, k, Z, Z, p, L, Z, zq, Z, Z, p, -L, Z, zq, Z, Z]
        starts.append(z)
        print("k", show(k), "xi", show(xi), "p", show(p), "L", show(L))
    print("K_Q", show(kg), "C3", show(cc))
    return B0, C0, starts


class S:
    # Laurent series in h with polynomial coefficients in X.
    def __init__(self, terms):
        self.d = terms

    def __getitem__(self, i):
        return self.d.get(i, P([]))

    def __add__(a, b):
        b = ss(b)
        return S({i: a[i] + b[i] for i in a.d.keys() | b.d.keys()})

    __radd__ = __add__

    def __neg__(a):
        return S({i: -v for i, v in a.d.items()})

    def __sub__(a, b):
        return a + -ss(b)

    def __rsub__(a, b):
        return -a + b

    def __mul__(a, b):
        b = ss(b)
        d = {}
        for i, t in a.d.items():
            for j, v in b.d.items():
                if i + j <= 10:
                    d[i + j] = d.get(i + j, P([])) + t * v
        return S(d)

    __rmul__ = __mul__

    def shift(a, n):
        return S({i + n: f for i, f in a.d.items()})

    def coeff(a, i):
        return S({j: P([v[i]]) for j, v in a.d.items()})

    def divide(a, b):
        assert not any(i < 0 for i in b.d)
        assert b[0].degree() == 0
        d = {}
        for i in range(min(a.d), 9):
            q = a[i] - sum((v * b[i - j] for j, v in d.items()), P([]))
            d[i] = q * (I / b[0][0])
        return S(d)


def ss(f):
    if isinstance(f, S):
        return f
    return S({0: f if isinstance(f, P) else P([f])})


def scalar(f):
    return S({i: P([f[i]]) for i in range(f.degree() + 1)}) if f else ss(Z)


def direct(B0, C0, z0, dz, D3=None, dB=0, dC=0):
    # Build the coefficient jet directly, including changes z=z0+h*dz.
    z = [P([c, q]) for c, q in zip(z0, dz, strict=True)]
    ell, k, theta, Theta = z[:4]
    f0, g0, omega, beta = shape(ell, k)
    f0, g0 = [[c if isinstance(c, P) else P([c]) for c in v] for v in [f0, g0]]
    inv = shape_inverse([v[0] for v in f0], [v[0] for v in g0])
    tg = {2: A, 3: B0, 4: C0, 5: D3 if D3 is not None else P([]), 6: P([])}
    fc = {}
    gc = {}
    wc = {}
    ca = []
    ga = []
    j1 = []
    m1 = []

    # In each order the same 6 by 6 linear system acts on all X columns.
    def solve(rhs):
        zinv = (inv * M([[rhs[i][j] for j in range(7)] for i in range(1, 7)])).tolist()
        a, b, c, d, e, j = map(P, zinv)
        return [a, b, c], [d, e, j], rhs[0] - a * g0[0][0] - d * f0[0][0]

    def cross(rhs, j, ft, gt):
        for n in range(2, j):
            for a in range(3):
                for b in range(5):
                    rhs[a + b] -= ft[n][a] * g0[b][j - n] + gt[n][a] * f0[b][j - n]

    f2, g2 = {}, {}
    for j in range(2, 7):
        rhs = [P([]) for _ in range(7)]
        rhs[0] = -A * omega[j - 2]
        rhs[8 - j] += 4 * tg[j]
        if j >= 4:
            rhs[2] += 4 * x**3 * Theta[j - 4]
        if j == 4:
            rhs[5] += 4 * dB * Q
        if j == 5:
            rhs[4] += 4 * dC * x**3
        cross(rhs, j, fc, gc)
        for n in range(2, j):
            for a in range(3):
                for b in range(3):
                    if j - n >= 2:
                        rhs[a + b] -= (fc[n][a] * gc[j - n][b]) % R
                    rhs[a + b + 1] -= (fc[n][a] * gc[j + 1 - n][b]) // R
        fc[j], gc[j], wc[j] = solve(rhs)
        # Auxiliary order-two response, as a function of the moving shape.
        rhs = [P([]) for _ in range(7)]
        rhs[0] = P([-omega[j - 2]])
        if j == 2:
            rhs[6] = P([4])
        cross(rhs, j, f2, g2)
        f2[j], g2[j], wv = solve(rhs)
        ca.append((f2[j][2][0] - g2[j][2][0]) / 2)
        ga.append(wv[0])
        j1.append((f2[j][1][0] - g2[j][1][0]) / 2)
        m1.append((f2[j][1][0] + g2[j][1][0]) / 2)
    ca, j1, m1 = (scalar(P(w)) for w in [ca, j1, m1])
    gam = scalar(P(ga)) - scalar(beta) * ca

    def build(base, co):
        U = sum((scalar(a).shift(i) * R**i for i, a in enumerate(base)), ss(Z))
        return U + sum(
            (ss(q).shift(i + j) * R**i for j, m in co.items() for i, q in enumerate(m)),
            ss(Z),
        )

    f = build(f0, fc)
    g = build(g0, gc)
    mean = ((f + g) * (I / 2)).shift(-4)
    J = ((f - g) * (I / 2)).shift(-3)
    C = S({i: q // H for i, q in J.d.items()}) - scalar(ell).shift(-1)
    Ah = (S(wc) - scalar(beta) * (C - R).shift(1)).shift(-2).divide(gam)
    Rh = C - (ca * Ah).shift(1)
    Qt = scalar(theta).shift(1) * x**3 + Q
    rows = []
    for idx in [4, 10]:
        p, L, zA, zQ, z2, z1 = map(scalar, z[idx : idx + 6])
        y = (2 * ca * L * L + 2 * L * (ss(I) - j1) - m1).divide(p * 2)
        Z0 = (
            (p * Rh).shift(-1)
            + y * Ah
            + (zA * Ah + zQ * Qt + z2 * x**2 + z1 * x).shift(1)
        )
        res = (
            ss(H**2)
            - mean
            + 2 * (L * (C * H - J)).shift(-1)
            + (L * L * C * C).shift(-2)
            - Z0 * Z0
        )
        res = res - res.coeff(14) * H - res.coeff(7) * Rh
        big = S({i: q // R for i, q in res.d.items()})
        low = S({i: q % R for i, q in res.d.items()})

        def project(v):
            w = Ah.coeff(6) * v - v.coeff(6) * Ah
            s = w.coeff(5)
            return s, w.coeff(3) - Qt.coeff(3) * w.coeff(4) - 2 * s

        bs, bt = project(big)
        ls, lt = project(low)
        rows.extend([big.coeff(i) for i in [6, 4, 2, 1]])
        rows.extend([bs, ls.shift(1), bt.shift(-1), lt])
    assert all(v[0][0].contains(0) for v in rows), [
        (i, v[0][0]) for i, v in enumerate(rows) if not v[0][0].contains(0)
    ]
    assert all(all(q[0].contains(0) for i, q in v.d.items() if i < 0) for v in rows)
    return [[v[i][0] for v in rows] for i in [1, 2]]


def jet(B0, C0, z0, D3=None):
    def evaluate(d):
        return direct(B0, C0, z0, d, D3)

    b = evaluate([Z] * 16)[0]
    cols = []
    for j in range(16):
        d = [Z] * 16
        d[j] = I
        cols.append([a - u for a, u in zip(evaluate(d)[0], b)])
    mat = M(cols).transpose()
    inv = mat.inv()
    z1 = (-inv * M([[v] for v in b])).entries()
    assert z1[3].contains(0)
    v1, v2 = evaluate(z1)
    assert all(q.contains(0) for q in v1)
    z2 = (-inv * M([[v] for v in v2])).entries()
    sensitivity = []
    for dB, dC in [(1, 0), (0, 1)]:
        direction = direct(B0, C0, z0, [Z] * 16, D3, dB, dC)[0]
        moved = (-inv * M([[v - y] for v, y in zip(direction, b)])).entries()
        sensitivity.append(moved[3])
    assert 10 < 100 * sensitivity[1] < 13
    print("theta2", show(z2[3]), "d theta(0) in B,C", list(map(show, sensitivity)))
    return z2[3], sensitivity


if __name__ == "__main__":
    B0, C0, starts = skeleton()
    both = [jet(B0, C0, z0) for z0 in starts]
    c1, c2 = [q[0] for q in both]
    det = M([q[1] for q in both]).det()
    print("det", show(det))
    assert -105 < c1 < -104 and -99 < c2 < -98
    assert 3 < 1000 * det < 4
    print("PASS")
