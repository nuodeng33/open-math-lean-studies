"""Four universal angular arcs for the rho=0 simultaneous limit.
Only python-flint is required. All certifications use outward balls.
"""

from flint import arb, arb_series, ctx

if not __debug__:
    raise RuntimeError("assertions required")
ctx.prec = 160
ctx.cap = 2
# [g_left,g_right] scaled by 10000; proposal for p, then proposals for x.
# Each group uses one numerator X, followed by one or two denominators.
arcs = [
    (17455, 17525, "-.785", ("9.75", "-.015", "2.04")),
    (35105, 35135, ".6312", ("-39", ".988")),
    (34900, 35015, ".798", ("12.5", ".83")),
    (20485, 20630, "1.303", ("-.037", "-10.1")),
]


def curve(p, g):
    A = 16 * p**2 + 2 * p - 3
    B = -160 * p**2 + 16 * p + 6
    C = 384 * p**2 + 32 * p - 11
    val = ((A * g + B) * g + C) * g - 256 * p * p - 128 * p
    dp = (((32 * p + 2) * g - 320 * p + 16) * g + 768 * p + 32) * g - 512 * p - 128
    dg = (3 * A * g + 2 * B) * g + C
    return val, dp, dg


def coeff(p, g):
    z = 6 / (1 + 2 * p)
    P = g / p - 3 * g + 2 * z
    U = g - 6 + z
    return p, p / g, U / P, -1 / P


def eq(c, x, details=False):
    p, o, a, b = c
    v = x - x * x / 2
    V = 1 + x
    L = p * V - x - v / 2  # l/v
    phi = (2 * o + p * x + v) * L + v / 2 - o * V
    psi = (o + 2 * o * x + v * p + v) * L
    om = (o * x + 2 * o * v + v * p) * L + v * L**2 / 2
    den = b - a * (a + x)
    num = a * psi - b * phi
    y = den * (psi + om) + (a + b + x * (1 + a) + v) * num
    if not details:
        return y
    K = num / den  # seventh correction / v
    # Divide eta and the 11th half coefficient by v.
    eta = (p + x) * L + v - 2 * o * V - (K + phi) / a
    tau = (x - 1) * b * K + v * (a * K + o * L) + v * (K + 2 * o * L) + p * v * L**2
    assert abs(v) > 0 and abs(den) > 0 and abs(a) > 0
    return eta * v, tau / eta


def dx(c, x):
    return eq(c, arb_series([x, 1]))[1]


def center(g, p0, x0):
    p = arb(p0)
    for _ in range(7):
        J, D, _ = curve(p, g)
        p = (p - J / D).mid()
    C = coeff(p, g)
    X = []
    for y in x0:
        x = arb(y)
        for _ in range(11):
            x = (x - eq(C, x) / dx(C, x)).mid()
        X.append(x)
    return p, X


tiny = arb(2) ** -92


def hull(m, r):
    return m + arb(0, r.upper())


def sgn(x):
    assert x > 0 or x < 0
    return 1 if x > 0 else -1


def cell(bounds, params):
    left, right = bounds
    G = left.union(right)
    g = G.mid()
    p, X = center(g, *params)
    J, Jp, Jg = curve(p, g)
    r = max(tiny, (2 * abs(Jg / Jp) * G.rad()).upper())
    for _ in range(8):
        P = hull(p, r)
        _, Dp, Dg = curve(P, G)
        assert abs(Dp) > 0
        corr = ((abs(J) + abs(Dg) * G.rad()) / abs(Dp)).upper()
        if corr < r:
            break
        r = 2 * corr + tiny
    else:
        raise AssertionError("p")
    PP = hull(p, corr)
    P = PP
    D = 88 * G**2 - 52 * G**2 / P + G**2 / P**2 - 420 * G + 112 * G / P + 1176
    assert D > 0 and abs(1 + 2 * P) > 0 and abs(P) > 0
    C = coeff(P, G)
    assert all(t.is_finite() and abs(t) > 0 for t in C)
    C0 = coeff(p, g)
    Cg = coeff(arb_series([P, -Dg / Dp]), arb_series([G, 1]))
    outer = []
    inner = []
    signs = []
    ratios = []
    for i, x in enumerate(X):
        f = eq(C0, x)
        f_g = eq(Cg, x)[1]
        radius = (2 * (abs(f) + abs(f_g) * G.rad()) / abs(dx(C0, x)) + tiny).upper()
        T = hull(x, radius)
        f_x = dx(C, T)
        assert abs(f_x) > 0
        d = ((abs(f) + abs(f_g) * G.rad()) / abs(f_x)).upper()
        assert d < radius
        root = hull(x, d)
        outer.append(T)
        inner.append(root)
        eta, ratio = eq(C, root, True)
        signs.append(sgn(eta))
        ratios.append(ratio)
        if i:
            sgn(ratio)
    assert all(not a.overlaps(b) for i, a in enumerate(inner) for b in inner[:i])
    return P, inner, outer, signs, ratios


def join(a, b, params, depth=0):
    assert depth < 18
    try:
        return [(a, b, cell((a, b), params))]
    except (AssertionError, ZeroDivisionError, ValueError):
        m = (a + b) / 2
        return join(a, m, params, depth + 1) + join(m, b, params, depth + 1)


def check():
    covered = set()
    for i, (a, b, p, X) in enumerate(arcs):
        low, high = arb(a) / 10000, arb(b) / 10000
        params = (p, X)
        rows = join(low, high, params)
        print("arc", i + 1, "cells", len(rows))
        values = []
        edges = [rows[0][0]] + [r for l, r, c in rows]
        for j, t in enumerate(edges):
            D = cell((t, t), params)
            for _, _, row in rows[max(0, j - 1) : j + 1]:
                # Check the same root at both ends and on both incident intervals.
                assert row[0].overlaps(D[0])
                assert abs(curve(row[0].union(D[0]), t)[1]) > 0
                assert all(x.contains(y) for x, y in zip(row[2], D[1]))
            if j in (0, len(edges) - 1):
                sig, rat = D[3:]
                values.append([rat[0] / r for r in rat[1:]])
        for j, (x, y) in enumerate(zip(*values), 1):
            typ = sgn(rat[j]), sig[0] * sig[j]
            print("  signs", typ, "range", x.str(7), y.str(7))
            assert x * y < 0
            if x < -1 or y < -1:
                covered.add((*typ, -1))
            if x > 1 or y > 1:
                covered.add((*typ, 1))
    assert len(covered) == 8


if __name__ == "__main__":
    check()
