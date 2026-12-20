"""Arb verification of two entire arcs on B's homogeneous eight-row locus.
All polynomial arithmetic in the acceptance checks is untruncated.
"""

from b9_cert import verify_sign
from flint import arb as B
from flint import arb_mat as M
from flint import arb_poly as P
from flint import ctx, fmpq

ctx.prec = 420
SEEDS = {
    1: [
        "-0.0074174080266574",
        "0.0637952660838266",
        "-0.0538627093082291",
        "0.1579453573435467",
        "0.1015051897657359",
        "0.1268830252114991",
        "-0.0004013575808648",
        "0.037185011267737",
    ],
    -1: [
        "0.014971640670364",
        "-0.0369402098411662",
        "0.0400119228313205",
        "0.0568335369833333",
        "0.0188341663345499",
        "0.211093885763201",
        "0.2585454381248958",
        "-0.0644370919848373",
    ],
}
DIRECTIONS = [[(12, 1)], [(11, 1)], [(10, 1)], [(8, 1)]]


def eval8(A, bb, z, guards=False):
    t, e, s, w, d, v, u, o = z
    one = bb**0
    zero = one * 0
    k = one * (-3 * A) * fmpq(1, 2)
    l = -3 * bb * fmpq(1, 2)
    h = 10 * A * bb
    chi = 5 * A * bb * fmpq(1, 2)
    p = [
        t,
        e,
        s,
        o + k * d + l * (v - 2 * k * u),
        w,
        d,
        v,
        -A * bb * fmpq(1, 2),
        u,
        -bb * fmpq(1, 2),
        -one * A * fmpq(1, 2),
        zero,
        one,
    ]
    r = [one]
    for i in range(1, 30):
        r.append(-sum(p[12 - j] * r[i - j] for j in range(1, min(i, 12) + 1)))
    m = [sum(r[j] * r[i - j] for j in range(i + 1)) for i in range(26)]
    c = [sum(m[j] * r[i - j] for j in range(i + 1)) for i in range(10)]
    theta = o - 2 * A * k * k * l + bb * l * l + chi * k * k

    def pack(f1, f2, du):
        return [
            f1(21),
            f1(22),
            f1(23),
            f1(25),
            f1(26) + k * f1(24),
            f1(27) + l * f1(24),
            f1(29) - 2 * k * l * f1(24),
            h * (f2(13) + k * f2(11) + l * f2(10)) + theta * f2(9) + du * m[9],
        ]

    F = pack(r.__getitem__, m.__getitem__, 0)
    cols = DIRECTIONS + [
        [(7, 1), (9, k)],
        [(6, 1), (9, l)],
        [(4, 1), (9, -2 * k * l)],
        [(9, 1)],
    ]
    deriv = []
    for j, terms in enumerate(cols):

        def dx(i, L=terms):
            return -sum(q * m[i - a] for a, q in L if i >= a)

        def dd(i, L=terms):
            return -2 * sum(q * c[i - a] for a, q in L if i >= a)

        deriv.append(pack(dx, dd, int(j == 7)))
    Jac = [list(row) for row in zip(*deriv)]
    if not guards:
        return F, Jac
    D = [
        zero,
        m[7] * h - 5 * bb * m[9] * fmpq(1, 2),
        m[6] * h - 5 * A * m[9] * fmpq(1, 2),
        chi * h,
        m[4] * h - m[9],
        bb * h,
        A * h,
        zero,
        h,
    ]

    def val(i):
        return D[i] if 0 <= i <= 8 else zero

    def G(i):
        return h**3 * r[20 - i] - sum(
            D[j] * (h**2 * p[i - j] + m[9] * val(i - j))
            for j in range(max(0, i - 12), min(i, 8) + 1)
        )

    g12 = G(12)
    g10 = G(10) - g12 * p[10]
    g9 = G(9) - g12 * p[9]

    def GG(i):
        return h * (G(i) - g12 * p[i]) - g10 * D[i - 2] - g9 * D[i - 1]

    def SS(i):
        return val(i - 4) + k * val(i - 2) + l * val(i - 1) - h * p[i]

    def pair(fn):
        t = fn(8)
        return tuple(fn(i) - t * j for i, j in ((6, A), (5, bb), (3, chi)))

    s6, s5, s3 = pair(SS)
    g6, g5, g3 = pair(GG)
    return F, Jac, [g5 * s6 - g6 * s5, g3 * s6 - g6 * s3, h**4 * s6, m[9]]


def series(J, n):
    return [M([[g[k] for g in row] for row in J]) for k in range(n)]


def fact(A, bb, x, n):
    for _ in range(6):
        f, j = eval8(A, bb[0], x)
        dx = M(j).solve(M(8, 1, f))
        x = [(z - dx[i, 0]).mid() for i, z in enumerate(x)]
    p = [P([y]) for y in x]
    # Newton doubling by truncated power series. Only a predictor.
    k = 1
    while k < n:
        f, j = eval8(A, bb, p)
        L = min(k, n - k)
        vals = series(j, L)
        G = vals[0].inv().mid()
        dx = []
        for s in range(L):
            q = M(8, 1, [g[k + s] for g in f])
            for j1 in range(1, s + 1):
                q += vals[j1] * dx[s - j1]
            dx.append((-G * q).mid())
        p = [
            P([g[i] for i in range(k)] + [q[j, 0] for q in dx]) for j, g in enumerate(p)
        ]
        k += L
    return p


def leftinv(J, n):
    mat = series(J, n)
    a = mat[0].inv().mid()
    L = [a]
    for k in range(1, n):
        y = a * mat[k]
        for i in range(1, k):
            y += L[i] * mat[k - i]
        L.append((-y * a).mid())
    return [[P([z[i, j] for z in L]) for j in range(8)] for i in range(8)]


def pn(f):
    return sum((abs(q) for q in f.coeffs()), B(0))


def certify(A, b0, b1, x, n=72, ln=15, verbose=False):
    bb = P([b0, b1 - b0])
    p = fact(A, bb, x, n)
    F, J, g = eval8(A, bb, p, True)
    L = leftinv(J, ln)
    fp = max(pn(f).upper() for f in F)
    sz = max(pn(f).upper() for f in p + [bb])
    slope = max(pn(f.derivative()).upper() for f in p + [bb])
    inv = max(sum(pn(g) for g in row).upper() for row in L)
    contraction = max(
        sum(
            pn(sum(row[k] * J[k][j] for k in range(8)) - int(i == j)) for j in range(8)
        ).upper()
        for i, row in enumerate(L)
    )
    if verbose:
        print(
            "F,siz,der,inv,contr",
            *(float(u) for u in (fp, sz, slope, inv, contraction)),
            flush=True,
        )
    assert max(j.degree() for j in F) < 1200
    return p, g, [fp, sz, slope, inv, contraction]


def guard_tests(g, A):
    # Normalize to real [0,1]. Interval Horner only for 4 guard polynomials.
    dg = [a.derivative() for a in g]
    noise = B(0, "1e-20")

    def sub(lo, hi, depth=0):
        z = B((lo + hi) / 2, (hi - lo) / 2)
        m, n, D, a = [f(z) + noise for f in g]
        dm, dn, dD, _ = [f(z) + noise for f in dg]
        if (
            D < 0
            and A * a < 0
            and (
                m * dn - dm * n > 0
                and 15 * m * (D * dn - dD * n) - 17 * n * (D * dm - dD * m) < 0
            )
        ):
            return 1
        assert depth < 18, (lo, hi, m, n, D, a)
        mid = (lo + hi) / 2
        return sub(lo, mid, depth + 1) + sub(mid, hi, depth + 1)

    return sub(B(0), B(1))


def arc(a):
    n = 80
    L, U = (7200, 28400) if a == 1 else (50000, 310000)

    def coords(j):
        return B(j * a) / 1000000

    X = list(map(B, SEEDS[a]))
    verify_sign(a, eval8)
    prev = None
    panels = checks = 0
    spacings = (
        [
            34,
            24,
            34,
            48,
            34,
            48,
            68,
            48,
            68,
            96,
            67,
            94,
            132,
            92,
            129,
            181,
            127,
            178,
            250,
            175,
            246,
            345,
            242,
            339,
            475,
            333,
            467,
            654,
            458,
            642,
            899,
            629,
            881,
            1234,
            864,
            1210,
            1695,
            1800,
            1800,
            1800,
            1800,
            460,
        ]
        if a == 1
        else [
            4500,
            6301,
            8822,
            6175,
            8646,
            12105,
            8474,
            11864,
            8305,
            5814,
            8140,
            5698,
            7978,
            5585,
            7820,
            5474,
            7664,
            10730,
            7511,
            10516,
            7361,
            10306,
            14429,
            10100,
            14141,
            19798,
            12871,
            12872,
        ]
    )
    for size in spacings:
        assert size > 0
        x, y = coords(L), coords(L + size)
        p, g, (fp, sz, slope, inv, contr) = certify(a, x, y, X, n, 14)
        assert (
            fp < B("1e-68")
            and sz < 1
            and slope < 1
            and inv < 100000
            and contr < B("0.25")
        )
        assert max(j.degree() for j in p) <= 79
        assert a * x > B("0.007") and a * y > B("0.007")
        if prev is not None:
            assert all(abs(f[0] - g0) < B("1e-58") for f, g0 in zip(p, prev))
        else:
            left = [f(0) + B(0, "1e-20") for f in g]
        prev = [f(1) for f in p]
        X = [i.mid() for i in prev]
        c = guard_tests(g, a)
        panels += 1
        checks += c
        L += size
    assert L == U
    right = [f(1) + B(0, "1e-20") for f in g]
    x, y = left[0] / left[2], left[1] / left[2]
    z, w = right[0] / right[2], right[1] / right[2]
    print("actual endpoints", *[float(i) for i in (x, y, z, w)])
    assert x > 0 and y < 0 and z < 0 and w > 0 and x * w - y * z < 0
    assert (-y) ** 15 * (-z) ** 17 > w**15 * x**17
    print("PASS sign", a, "Taylor panels", panels, "angular tests", checks, flush=True)


if __name__ == "__main__":
    arc(1)
    arc(-1)
