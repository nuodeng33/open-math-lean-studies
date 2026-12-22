"""B contact tests in the quartic limit. Run after quartic_lines32.py."""

import json
from pathlib import Path

import sympy as sym
from flint import arb, arb_mat, arb_poly, ctx

from quartic_lines32 import Bsys, Jet, jac, line, norm, refine, size

if not __debug__:
    raise RuntimeError("Enable assertions.")
ctx.prec = 160


def cusp(xp, y):
    a, b, c, d, e = xp[:5]
    p, m, w, u, v, _z = y
    R2b = -5 * a**4 + 12 * a * a * b - 6 * a * c - 3 * b * b
    R2c = 4 * a**3 - 6 * a * b + 2 * c
    R1b = a**5 - 8 * a**3 * b + 6 * a * a * c + 9 * a * b * b - 6 * b * c
    R1c = -(a**4) + 6 * a * a * b - 4 * a * c - 3 * b * b
    DD = R2b * R1c - R2c * R1b
    Vb = -3 * a * a - 2 * a * d + 2 * b - d * d + e
    Vc = 2 * a + d
    Ve = -a * a - 2 * a * d + b - 3 * d * d + 2 * e
    q2 = p - 3 * a
    q1 = m - 3 * b - a * q2
    q0 = w - a * q1 - b * q2 - 3 * c
    R2w = u - a * q0 - b * q1 - c * q2
    R1w = v - b * q0 - c * q1
    Vw = q1 - d * (q2 - 3 * d) - 3 * e
    AA = Vb - 2 * Ve
    BB = Vc
    XX = Vw + 3 * Ve
    HH = DD * XX - AA * (R2w * R1c - R1w * R2c) - BB * (R1w * R2b - R2w * R1b)
    return DD, HH


def target(s, u=0, v=1):
    return [
        s * arb("0.1"),
        s * s,
        -s * s * s * arb("0.001"),
        u * s * s * s * s * arb("0.0001"),
        -v * s * s * s * s * s * arb("0.00001"),
        -1,
    ]


def mainjac(x, u=0, v=1):
    p = [arb_poly([val]) for val in x]
    mats = []
    vals = None
    for i in range(16):
        p[i][1] = 1
        y = target(p[15], u, v)
        fs = Bsys(p[:15], y)
        _DD, HH = cusp(p[:5], y)
        fs.append(HH)
        if vals is None:
            vals = arb_mat([[v0[0]] for v0 in fs])
        mats.append([v0[1] for v0 in fs])
        p[i][1] = 0
    return vals, arb_mat(mats).transpose()


def run(u=0, v=1):
    rows = json.loads(
        Path(__file__).with_name("quartic-lines32.json").read_text(encoding="ascii")
    )
    z = next(
        r for a, b, c, d, e, f, r in rows if (a, b, c, d, e) == (1, -1, u, v, 16384)
    )
    x = [arb(i) / 10**14 for i in z] + [arb("0.3125")]
    for i in range(9):
        fs, J = mainjac(x, u, v)

        x = [(a - b).mid() for a, b in zip(x, (J.inv() * fs).entries())]
    fs, J = mainjac(x, u, v)
    r = arb(2) ** -70
    Z = [v0 + arb(0, r) for v0 in x]
    B = J.inv().mid()
    _, Jbox = mainjac(Z, u, v)
    I = arb_mat([[int(i == j) for i in range(16)] for j in range(16)])
    z1 = norm(B * fs) / r + norm(I - B * Jbox)
    print("contract", z1.str(9), Z[-1].str(14), flush=True)
    assert 0 not in B.det() and z1 < arb("1e-14")
    assert arb("0.293") < Z[15] < arb("0.295")
    print("z", (-(10**6) / Z[-1] ** 6).str(15), flush=True)
    print("D", cusp(Z[:5], target(Z[15], u, v))[0].str(10), flush=True)
    assert abs(cusp(Z[:5], target(Z[15], u, v))[0]) > arb("0.028")
    det0 = arb_mat([u0[:15] for u0 in Jbox.tolist()[:15]]).det()
    assert det0 > 14 and Z[7] > arb("0.56") and 1 + 10 * Z[7] * Z[10] < arb("-0.90")
    print("Bdet", det0.str(7), flush=True)
    print("k,guard", Z[7].str(7), (1 + 10 * Z[7] * Z[10]).str(7), flush=True)
    return Z


def fields(xx):
    a, b, c, d, e = xx
    q = a + arb("0.5") * d
    P = [c, b, a, 1]
    D = [e, d, 1]

    def div(a, b):
        r = a.copy()
        q = [0] * (len(a) - len(b) + 1)
        for i in reversed(range(len(q))):
            q[i] = r[i + len(b) - 1]
            for j in range(len(b) - 1):
                r[i + j] = r[i + j] - q[i] * b[j]
        return q, r[: len(b) - 1]

    J, R = div([0] * 8 + [1], P)
    K, V = div(J, D)
    return [
        R[2],
        R[1] - R[2] * d,
        K[1] - b + 2 * q * d,
        V[1],
        K[0] - c + 2 * q * e,
        V[0],
        R[0] - R[2] * e,
    ]


def raw(X):
    result = fields([Jet(a, [int(i == j) for j in range(15)]) for i, a in enumerate(X)])
    return [p.p for p in result], [p.g[:5] for p in result]


def jets(z):
    x = z[:5]
    _, J0 = raw(x)
    active = (1, 2, 4)
    R = arb_mat([[row[i] for i in active] for row in J0[:3]]).inv()
    X = [arb_poly([a]) for a in x]
    X[0][1] = arb("-0.5")
    X[3][1] = 1
    for i in range(1, 5):
        f = fields(X)
        t = (-R * arb_mat([[v[i]] for v in f[:3]])).entries()
        for j, c0 in zip(active, t):
            X[j][i] = c0
    f, J = raw(X)
    assert all(0 in f[3][i] for i in range(1, 4)) and arb("2.56") < f[3][4] < arb(
        "2.58"
    )
    print("Order four coefficient", f[3][4].str(8), flush=True)

    def matj(k):
        return arb_mat(
            [
                [
                    (v[k] if isinstance(v, arb_poly) else (v if k == 0 else 0))
                    for v in row
                ]
                for row in J[:4]
            ]
        )

    I = arb_mat([[int(i == j) for i in range(5)] for j in range(5)])
    A = [I]
    for i in range(1, 4):
        W0 = arb_mat(4, 5)
        for j in range(1, i + 1):
            W0 += matj(j) * A[i - j]
        Z = -R * arb_mat(W0.tolist()[:3])
        B = arb_mat(5, 5)
        for j, h0 in enumerate(active):
            for k in range(5):
                B[h0, k] = Z[j, k]
        A.append(B)
    mat = []
    for i in range(1, 4):
        G = arb_mat(4, 5)
        for j in range(i + 1):
            G += matj(j) * A[i - j]
        assert all(0 in u for row in G.tolist()[:3] for u in row)
        mat.append(G.tolist()[3])
    det3 = arb_mat([[row[i] for i in active] for row in mat]).det()
    assert det3 < -1050
    print("Three-row minor", det3.str(8))
    return X


def algebra():
    t, A, B, C, d, e, p, m, w, u, v, z = sym.symbols("t A B C d e p m w u v z")
    P = t**3 + A * t * t + B * t + C
    D = t * t + d * t + e
    J, R = sym.div(t**8, P, t)
    K, V = sym.div(J, D, t)
    W = 3 * t**6 + p * t**5 + m * t**4 + w * t**3 + u * t**2 + v * t + z
    jw, rw = sym.div(W, P, t)
    kw, vw = sym.div(jw, D, t)

    def coeff(f, i):
        return sym.expand(f).coeff(t, i)

    beta = coeff(R, 2)
    chi = coeff(K, 1) - B + (2 * A + d) * d
    nu = coeff(V, 1)
    assert sym.expand(chi - A**2 - 3 * A * d + 2 * B - 2 * d**2 + e) == 0
    M = sym.Matrix([beta, coeff(R, 1), chi, nu]).jacobian([B, C, e])
    q0 = sym.Matrix([coeff(rw, 2), coeff(rw, 1), coeff(kw, 1), coeff(vw, 1)])
    DD, HH = cusp([A, B, C, d, e], [p, m, w, u, v, z])
    assert sym.expand(M[:3, :].det() + DD) == 0
    expected = (
        -(A**8)
        + 4 * A**6 * B
        - 6 * A**4 * B**2
        + 8 * A**3 * B * C
        - 12 * A**2 * C**2
        + 24 * A * B**2 * C
        - 9 * B**4
        - 12 * B * C**2
    )
    assert sym.expand(DD + expected) == 0
    assert sym.expand(M.row_join(q0).det(method="domain-ge") + HH) == 0

    h = sym.Symbol("h")
    # One nonsingular pair (B,C) of first-order pivots.
    trial = {
        A: 1 - h / 2,
        B: -7 * h + 231 * h * h / 4,
        C: -8 * h + 285 * h * h / 4,
        d: d + h,
        e: e
        + (16 + 5 * d / 2) * h
        + (sym.Rational(3, 4) - sym.Rational(231, 2)) * h * h,
    }
    for expr in [beta, coeff(R, 1) - d * beta, chi]:
        r = sym.Poly(sym.expand(expr.subs(trial, simultaneous=True)), h)
        assert r.nth(1) == r.nth(2) == 0
    r = sym.Poly(sym.expand(nu.subs(trial, simultaneous=True)), h)
    assert r.nth(1).diff(e) == 24
    solution = (d**3 + 11 * d * d + 7 * d + 3) / 6
    assert sym.expand(r.nth(1).subs(e, solution)) == 0
    third = sym.expand(r.nth(2).subs(e, solution))
    assert sym.cancel(third / (29 * d**3 + 34 * d * d + 29 * d - 168)).is_Rational
    assert third != 0
    print("Both determinant formulas and the cubic for the sample shape passed.")


def all_centers():
    data = json.loads(
        Path(__file__).with_name("quartic-lines32.json").read_text(encoding="ascii")
    )
    vals = []
    for mode, sgn, u, v, l, r, start in data:
        y = line(mode, sgn, arb(l + r) / 2**17, arb(r - l) / 2**17, u, v)
        x0 = refine([arb(i) / 10**14 for i in start], [g[0] for g in y])

        xp = [arb_poly([h]) for h in x0]

        B = jac(x0, [g[0] for g in y])[1].inv().mid()
        for k in range(1, 19):
            fk = Bsys(xp, y)
            co = (B * arb_mat([[p[k]] for p in fk])).entries()
            for pol, val in zip(xp, co, strict=True):
                pol[k] = -val.mid()
        rad = arb(2) ** -36
        A, b, c = [p[0] + arb(0, size(p - p[0]) + rad) for p in xp[:3]]
        g1 = (
            -8 * A**7
            + 24 * A**5 * b
            - 24 * A**3 * b**2
            + 24 * A * A * b * c
            - 24 * A * c * c
            + 24 * b * b * c
        )
        g2 = (
            4 * A**6
            - 12 * A**4 * b
            + 8 * A**3 * c
            + 48 * A * b * c
            - 36 * b**3
            - 12 * c * c
        )
        g3 = 8 * A**3 * b - 24 * A**2 * c + 24 * A * b * b - 24 * b * c
        DD, _ = cusp(xp, y)
        x = DD[0] + arb(0, size(DD - DD[0]) + rad * (abs(g1) + abs(g2) + abs(g3)))
        assert 0 not in x
        vals.append(abs(x).lower())
    assert len(vals) == 52 and min(vals) > arb("0.00024")
    print("Minimum pivot bound across all tubes", min(vals).str(7))


if __name__ == "__main__":
    all_centers()
    algebra()
    jets(run())
    jets(run(51, 50))
