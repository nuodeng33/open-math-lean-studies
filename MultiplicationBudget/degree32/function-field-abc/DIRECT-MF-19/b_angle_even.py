"""Finite-field and support verification for B-ANGLE-EVEN.
MSOLVE_CMD is an optional shell-free argument prefix for msolve 0.9.4.
"""

import os
import shlex
import subprocess
import tempfile
from pathlib import Path

import b_angles as ang
import sympy as sp

u, v, w, s, t, d, e, o, m = vars = sp.symbols("u v w s t d e o m")
A = 2
B = 2 * (m + 1)
k = -3
l = m - 3
h = 40
g = -2 * (m + 1)
chi = 2 * (m + 5)
a = -1
b = 3 * m - 1
P = [t, e, s, o + k * d + l * (v - 2 * k * u), w, d, v, g, u, b, a, 0, 1]


def allowed(i, j):
    return i % 2 == 0 or j % 2 == 0


Q = [1]
for i in range(1, 30):
    Q.append(
        sp.expand(
            (8 * m if i == 3 else 0)
            - sum(
                Q[i - j] * P[12 - j]
                for j in range(1, min(i, 12) + 1)
                if allowed(i - j, j)
            )
        )
    )
M = [1]
for i in range(1, 14):
    M.append(
        sp.expand(
            Q[i]
            - sum(
                M[i - j] * P[12 - j]
                for j in range(1, min(i, 12) + 1)
                if allowed(i - j, j)
            )
        )
    )
o0 = 2 * A * k * k * l - chi * k * k
alpha = M[9] / h
D = [0, M[7] - alpha * (B - l), M[6] - alpha * (A - k), chi, M[4] - alpha, B, A, 0, 1]


def mul(A, B, i):
    return sp.expand(
        sum(
            A[j] * B[i - j]
            for j in range(max(0, i - len(B) + 1), min(len(A), i + 1))
            if allowed(j, i - j)
        )
    )


def G(i):
    return sp.expand(Q[20 - i] - mul(P, D, i) - alpha * mul(D, D, i))


E = [0, sp.expand(G(9) - G(12) * P[9]), sp.expand(G(10) - G(12) * P[10])]


def GG(i):
    return sp.expand(G(i) - G(12) * P[i] - mul(E, D, i))


def C(i):
    return mul(D, [0, l, k, 0, 1], i) - P[i]


def proj(fn):
    return [sp.expand(fn(i) - a0 * fn(8)) for i, a0 in [(6, A), (5, B), (3, chi)]]


C6, C5, C3 = proj(C)
W6, W5, W3 = proj(GG)
M5 = sp.expand(C6 * W5 - C5 * W6)
M3 = sp.expand(C6 * W3 - C3 * W6)
F = [
    Q[21],
    Q[22],
    Q[23],
    Q[25],
    Q[26] + k * Q[24],
    Q[27] + l * Q[24],
    Q[29] - 2 * k * l * Q[24],
    GG(7),
    M5,
]
assert sp.expand(GG(7) - (M[13] + k * M[11] + l * M[10] + (o - o0) * M[9] / h)) == 0

prime = 65521
Fbase = [sp.expand(f.subs(m, 0)) for f in F]
fields = vars[:-1]


def normal(P):
    return sp.expand(P).as_numer_denom()[0]


def unit(polys, letters, exception=False):
    order = tuple(letters)
    with tempfile.TemporaryDirectory(dir=Path.cwd(), prefix="bev-") as path:
        inp = Path(path) / "system.in"
        out = Path(path) / "system.out"
        rows = []
        for p in polys:
            num, den = sp.Poly(p, *order).clear_denoms()
            assert int(num) % prime
            rows.append(str(den.as_expr()).replace("**", "^").replace(" ", ""))
        inp.write_bytes(
            (
                ",".join(map(str, order))
                + "\n"
                + str(prime)
                + "\n"
                + ",\n".join(rows)
                + "\n"
            ).encode()
        )
        exe = shlex.split(os.environ.get("MSOLVE_CMD", "msolve"))
        args = [
            "-l",
            "2",
            "-t",
            "1",
            "-g",
            "1",
            "-d",
            "4",
            "-c",
            "0",
            "-f",
            inp.relative_to(Path.cwd()).as_posix(),
            "-o",
            out.relative_to(Path.cwd()).as_posix(),
        ]
        subprocess.run(exe + args, check=True)
        result = "".join(
            x.strip() for x in out.read_text().splitlines() if not x.startswith("#")
        )
        if exception:
            assert set(result.strip("[]:").split(",")) == {str(z) + "^1" for z in order}
        else:
            assert result == "[1]:", result[:150]


def first():
    U, R = Fbase[1], Fbase[4]
    even = (t, s, w, v, u)
    unit([U, R, *[U.diff(i) for i in even]], even)
    unit([U, R, *[(R + e * U).diff(i) for i in even]], (*even, e))
    for i, z in zip((0, 2, 3, 5, 6), even):
        assert Fbase[i].diff(d).expand() == R.diff(z).expand()
        assert Fbase[i].diff(e).expand() == U.diff(z).expand()
    aa, bb, cc = sp.symbols("aa bb cc")
    Pe = [1, 0, u, v, w, s, t]
    M = [1]
    for i in range(1, 16):
        M.append(sp.expand(-sum(Pe[j] * M[i - j] for j in range(2, min(i, 6) + 1))))
    N = [sum(M[j] * M[i - j] for j in range(i + 1)) for i in range(14)]
    K = [M[11], M[13]] + [
        sp.expand(
            aa * (N[i + 9] + 3 * v * N[i + 6] - (3 * M[12] if i == 3 else 0))
            + bb * N[i + 7]
            + cc * N[i + 5]
        )
        for i in [0, 1, 2, 3, 4]
    ]
    # raw gradient order (t,e,s,w,d,v,u)
    weights = [2, 3, 4, 5, 6, 2, 4, 3]
    X = [u, v, w, s, t, d, e, o]

    def init(f):
        terms = sp.Poly(f, *X).terms()
        deg = max(sum(i * j for i, j in zip(m, weights)) for m, c in terms)
        return sp.expand(
            sum(
                c * sp.prod(k**i for k, i in zip(X, m))
                for m, c in terms
                if sum(i * j for i, j in zip(m, weights)) == deg
            )
        )

    target = [K[2], K[0], K[3], K[4], K[1], K[5], K[6]]
    for f, g in zip(Fbase, target):
        assert (
            sp.expand(init(f).subs(o, 0) + g.subs({aa: -1, bb: d, cc: e})) == 0
            if g not in K[:2]
            else sp.expand(init(f) - g) == 0
        )
    for ev, prev in [(v, {}), (s, {v: 0})]:
        for od, p2 in [(aa, {}), (bb, {aa: 0}), (cc, {aa: 0, bb: 0})]:
            sub = {**prev, **p2, ev: 1, od: 1}
            ff = K + ([M[15] + 3 * v * M[12]] if od == aa else [])
            vv = [z for z in (u, v, w, s, t, aa, bb, cc) if z not in sub]
            unit([f.subs(sub) for f in ff], vv, ev == v and od == bb)
    assert all(
        sp.expand(
            f.subs({v: 1, t: sp.Rational(2, 3), u: 0, w: 0, s: 0, aa: 0, bb: 1, cc: 0})
        )
        == 0
        for f in K
    )
    print("first charts pass", flush=True)


def exceptional():
    E = sp.symbols("E")
    Y = (u, w, s, t, e)
    Y0 = {u: 0, w: 0, s: 0, t: sp.Rational(2, 3), e: 0}
    W = [2, 3, 4, 5, 6, 3, 5, 3]

    def transform(f):
        P = sp.Poly(f, *fields)
        d = max(sum(a * b for a, b in zip(W, r)) for r, c in P.terms())
        return sp.expand(
            sum(
                c
                * E ** (d - sum(a * b for a, b in zip(W, r)))
                * sp.prod(t**j for t, j in zip(fields, r) if t != v)
                for r, c in P.terms()
            )
        )

    for r0, c0 in sp.Poly(Fbase[8], *fields).terms():
        if r0 in [(0, 1, 0, 0, 0, 0, 0, 3), (0, 0, 0, 0, 0, 1, 0, 3)]:
            continue
        for a0 in (0, 1):
            ex = (4, 6, 8, 10, 12, 4 + 2 * a0, 8 + 2 * a0, 5 + a0)
            assert sum(a * b for a, b in zip(ex, r0)) <= 6 + 3 * (5 + a0)
        assert sum(a * b for a, b in zip([0, 0, 0, 0, 0, 2, 2, 1], r0)) <= 5
        assert sum(a * b for a, b in zip(ex, r0)) < 24
    FE = [transform(f) for f in Fbase]
    assert all(f.subs({**Y0, E: 0}) == 0 for f in FE[:7])
    assert [f.subs({**Y0, E: 0}) for f in FE[7:]] == [
        6 * d - o**2 / 20,
        3 * o**3 / 1000 - 3 * d * o**3 / 1000,
    ]
    J = sp.Matrix(FE[:7]).jacobian(Y).subs({**Y0, E: 0})
    assert sp.factor(J.extract([0, 1, 2, 3, 6], range(5)).det()).subs(d, 1) % prime != 0
    assert 4 * J[0, :] + 3 * J[5, :] == sp.zeros(1, 5)
    assert (
        sp.expand((4 * FE[0] + 3 * FE[5]).diff(E).subs({**Y0, E: 0}) + 20 * (o - 3) / 3)
        == 0
    )
    print("exceptional pass", flush=True)


def angular():
    pv = [u, v, w, s, t, d, e]
    R = sp.Poly(
        sum(z * f for z, f in zip([t, e, s, w, d, v, u], F[:7])).subs(m, 0), *pv, o
    )
    phi = sum(
        sp.Rational(c, sum(i[:7])) * sp.prod(z**n for z, n in zip((*pv, o), i))
        for i, c in R.terms()
    )
    assert all(
        sp.expand(phi.diff(z) - f.subs(m, 0)) == 0
        for z, f in zip([t, e, s, w, d, v, u], F[:7])
    )
    x, y, r, j, V = sp.symbols("x y r j V")
    sub = {
        u: u,
        v: 8 * x + 2 * u,
        d: 8 * y + 2 * u,
        s: 8 * r - 3 * w,
        e: 8 * j - 3 * w,
        o: 40 * V,
    }
    P = sp.expand(phi.subs(sub, simultaneous=True) / 40)
    LP = sp.Poly(P, u, x, y, w, r, j, t, V)
    Q = 0
    for (i1, i2, i3, i4, i5, i6, i7, i8), coef in LP.terms():
        level = i1 + i2 + i3 + 2 * (i4 + i5 + i6) + 3 * i7 + i8
        assert level <= 7
        if level == 7:
            Q += coef * u**i1 * x**i2 * y**i3 * w**i4 * r**i5 * j**i6 * t**i7 * V**i8
        else:
            A0 = i2 + i5
            B0 = i3 + i6
            assert B0 + i8 <= 1 and 4 * (7 - level) >= 2 * A0 + i8 - 2
    correct = sp.expand(
        ang.new.subs(
            {
                ang.p: 8,
                ang.q: 8,
                ang.h: 40,
                ang.X: 8 * x,
                ang.Y: 8 * y,
                ang.s: 8 * r,
                ang.e: 8 * j,
                ang.T: 40 * V,
            }
        )
        / 40
    )
    assert sp.expand(Q - correct) == 0
    for first in (1, 0):
        var = sp.symbols("b0")
        val = {u: 1, t: var} if first else {u: 0, w: 1, t: var}
        angf = [Q.diff(i).subs(val) for i in (u, w, t, x, y, r, j)]
        angf.append(
            (sp.Rational(48, 5) * x * y - 2 * V * V + 6 * V * u - 3 * u * u).subs(val)
        )
        unit(angf, [var] + ([w] if first else []) + [x, y, r, j, V])
    D, b, z, Q = ang.D, ang.b0, ang.z, ang.r0
    assert sp.discriminant(sp.discriminant(D, b), z) % prime != 0
    dcoeff = sp.Poly(D, b)
    assert (
        sp.Poly(dcoeff.nth(2), z, modulus=prime)
        .gcd(sp.Poly(dcoeff.nth(1), z, modulus=prime))
        .degree()
        == 0
    )

    def rs(A, B):
        return sp.Poly(sp.resultant(A, B, b), z, modulus=prime)

    J = D.diff(z) * Q.diff(b) - D.diff(b) * Q.diff(z)
    assert rs(D, Q).gcd(rs(D, J)).degree() == 0
    assert sp.groebner(
        [ang.M[1, 1], ang.M[0, 1], sp.cancel(ang.g[1])], z, b, modulus=prime
    ).contains(sp.Integer(1))
    print("angular pass", flush=True)


def small():
    M = [
        (2, 1, 1, 0),
        (1, 1, 0, 1),
        (1, 0, 1, 1),
        (0, 1, 1, 1),
        (2, 1, 0, 1),
        (2, 0, 1, 1),
        (1, 1, 1, 1),
    ]
    dirs = [(2, a, max(2, 2 * a - 4), max(6, 2 * a)) for a in (2, 3, 4)] + [
        (0, 0, 1, 0),
        (0, 0, 0, 1),
    ]

    def exp0(x, j):
        U, V, W, S, T, D, E, O = x
        R = U + 2 * W + S + E + 2 * O * j
        return (R, V + S + O * j, D + E + O * j, T - O * j)

    def bound(m, b, j):
        v = tuple(x - y for x, y in zip(exp0(m, j), b))
        return tuple(sum(x * y for x, y in zip(v, i)) for i in dirs)

    rows = []
    for i, f in enumerate(Fbase[:7]):
        if i == 0:
            f = f - 2 * (o - 22) * t
        rem = 0
        for m0, c0 in sp.Poly(f, *fields).terms():
            for j0 in [0, 1] if m0[-1] else [0]:
                b = bound(m0, M[i], j0)
                term = c0 * sp.prod(x**k for x, k in zip(fields, m0))
                assert max(b) <= 0
                if b[-1] == 0 and max(b[:3]) == 0:
                    rem += term
        rows.append(sp.expand(rem))
    assert sp.factor(rows[1] - 2 * t * (s - 6 * u**2 - 3 * u * v + 3 * w)) == 0
    assert sp.factor(rows[2] - 2 * t * (e - 3 * d * u - 6 * u**2 + 3 * w)) == 0
    sub = {s: 6 * u**2 + 3 * u * v - 3 * w, e: 3 * d * u + 6 * u**2 - 3 * w, t: 1}
    g = [sp.expand(f.subs(sub)) for f in rows[3:]]
    assert g == [
        sp.expand(f)
        for f in [
            6 * (2 * d * u - d * v + 16 * u**2 + 2 * u * v),
            -2 * (14 * u**3 - 6 * u * w + 3 * u**2 * v + 3 * v * w) - 3 * v**2,
            -2 * (3 * d * u**2 + 3 * d * w + 14 * u**3 - 6 * u * w)
            - 6 * d * v
            + 15 * v**2,
            -4
            * (
                21 * d * u**2
                - 3 * d * w
                + 3 * d * u * v
                + 104 * u**3
                - 48 * u * w
                + 21 * u**2 * v
                - 3 * v * w
            ),
        ]
    ]
    h = [g[0], g[1] + 3 * v**2, g[2] + 6 * d * v - 15 * v**2, g[3]]
    assert sp.groebner([f.subs(u, 1) for f in h], d, v, w, modulus=prime).contains(
        sp.Integer(1)
    )
    s0 = sp.solve(Fbase[1].diff(t), s)[0]
    P = sp.expand(Fbase[4].diff(t).subs(s, s0))
    assert P.diff(w) == 12 * u - 6 * v + 2
    G = sp.Poly((3 * P.subs(v, 2 * u + sp.Rational(1, 3))).expand(), u, modulus=prime)
    assert G.gcd(G.diff()).degree() == 0
    print("pure t supports pass", flush=True)


def large_w():
    sub = {m: 0, s: s - 3 * w, e: e - 3 * w}
    F0 = [sp.expand(f.subs(sub)) for f in F[:7]]
    G = sp.expand(F0[0] - 2 * (o - 22) * t)
    F0[3] = sp.expand(F0[3] - 3 * F0[1] - 3 * F0[2])
    S = G.diff(w)
    J = F0[3].coeff(w, 2) / 3
    assert sp.expand(S + Fbase[7] + (o - 22) * (o + 198) / 20) == 0
    M = [(2, 1, 0), (2, 0, 1), (2, 0, 1), (2, 0, 1), (1, 1, 1), (1, 1, 1), (1, 1, 1)]
    dirs = [(1, 2, 3), (0, 1, 2), (0, 0, 1)]
    O = sp.symbols("O")

    def exp0(x):
        U, V, W, S, T, D, E, o = x
        return (U + V + 2 * S + D + 2 * E + 2 * o, W + o, T - o)

    def bound(m, b):
        v = tuple(x - y for x, y in zip(exp0(m), b))
        return tuple(sum(x * y for x, y in zip(v, i)) for i in dirs)

    rows = []
    for i, f in enumerate(F0):
        if i == 0:
            f = f - 2 * (o - 22) * t
        rem = 0
        terms = (u, v, w, s, t, d, e, O)
        for m0, c0 in sp.Poly(f.subs(o, 22 + O), *terms).terms():
            b = bound(m0, M[i])
            term = c0 * sp.prod(x**k for x, k in zip(terms, m0))
            assert max(b) <= 0
            if b[1] == 0:
                rem += term
        rows.append(sp.expand(rem))
    SS = S.subs(o, 22)
    JJ = J.subs(o, 22)
    assert sp.expand(rows[3] - t * SS - 3 * w**2 * JJ) == 0
    for z, f in zip([d, v, u], rows[4:]):
        assert sp.expand(f - w * t * SS.diff(z) - w**3 * JJ.diff(z)) == 0
    assert rows[1].diff(s) == rows[2].diff(e) == 2 * t
    lhs = sp.Matrix([u, v, d])
    H = sp.hessian(SS, lhs)
    off = sp.Matrix([SS.diff(i).subs({u: 0, v: 0, d: 0}) for i in lhs])
    center = -H.inv() * off
    z0 = dict(zip(lhs, center))
    c = sp.Matrix([JJ.diff(i) for i in lhs])
    assert H.det() % prime != 0
    assert (
        SS.subs(z0) == -sp.Rational(286, 3)
        and JJ.subs(z0) == 0
        and c.dot(H.inv() * c) == -sp.Rational(44, 3)
    )
    g = G.subs(o, 22)
    f = [g.diff(i) for i in (u, v, d, w, s, e)]
    g0 = 40 * F0[3].subs({o: 22, t: 0}) + 220 * g
    gb = sp.groebner([*f, g0], s, e, u, v, w, d, modulus=prime, order="grevlex")
    assert gb.contains(sp.Integer(1))
    print("w and finite pole pass", flush=True)


def rank_arc():
    U, R = F[1], F[4]
    P = sp.expand(R + e * U)
    Y = (u, w, s, t, e)
    Y0 = {u: 0, w: 0, s: 0, t: sp.Rational(2, 3), e: 0}
    a0 = sp.symbols("a0")

    def trans(f):
        W = [2, 3, 4, 5, 6, 2]
        Z = (u, v, w, s, t, e)
        P = sp.Poly(f, *Z)
        n = max(sum(i * j for i, j in zip(W, r)) for r, c in P.terms())
        return sp.expand(
            sum(
                c
                * a0 ** (n - sum(i * j for i, j in zip(W, r)))
                * sp.prod(x**j for x, j in zip(Z, r) if x != v)
                for r, c in P.terms()
            )
        )

    A = sp.Matrix([trans(f) for f in [U, R, *[P.diff(x) for x in (u, v, w, s, t)]]])
    J = A.jacobian(Y).subs({**Y0, a0: 0})
    chosen = (0, 2, 3, 4, 5)
    piv = J.extract(chosen, range(5))
    assert piv.det().as_numer_denom()[0] % prime != 0
    assert A.subs({**Y0, a0: 0}) == sp.zeros(7, 1)
    sol = dict(Y0)
    for level in range(1, 5):
        col = A.subs(sol).applyfunc(
            lambda poly, level=level: sp.expand(poly).coeff(a0, level)
        )
        upd = -piv.inv() * col.extract(chosen, [0])
        rem = col + J * upd
        if level < 4:
            assert rem == sp.zeros(7, 1)
        else:
            assert rem[1] == sp.Rational(55, 12)
        sol = {i: sol[i] + a0**level * d for i, d in zip(Y, upd)}
    print("rank exception PASS", flush=True)


def physical_odd():
    from flint import fmpz_mat, nmod_mat

    Z = sp.Symbol("Z")
    z = sp.Symbol("z")
    U, R = F[1], F[4]
    D0 = [t, e, s, -3 * d, w, d, v, 0, u, 0, -1, 0, 1]
    q0 = [1]
    for i in range(1, 30):
        q0.append(
            sp.expand(-sum(D0[12 - j] * q0[i - j] for j in range(1, min(12, i) + 1)))
        )
    mm = lambda k: sp.expand(sum(q0[i] * q0[k - i] for i in range(k + 1)))
    assert sp.expand(mm(13) - 3 * mm(11) + 2 * d * (6 * u - 3 * v + 1)) == 0
    pe = 1 - Z + u * Z**2 + v * Z**3 + w * Z**4 + s * Z**5 + t * Z**6
    C = (
        sp.series((1 - 3 * Z + z * Z**2) ** 3 / pe**3, Z, 0, 7)
        .removeO()
        .expand()
        .coeff(Z, 6)
        / 3
    )
    phi = sp.expand(d * R + e * U + d**3 * C.subs(z, e / d))
    for g, h in zip(
        [t, e, s, w, d, v, u],
        [q0[21], q0[22], q0[23], q0[25], q0[26] - 3 * q0[24], q0[27], q0[29]],
    ):
        assert sp.expand(phi.diff(g) - h) == 0
    s0 = sp.solve(U.diff(t), s)[0]
    t0 = sp.solve(U.diff(s).subs(s, s0), t)[0]
    assert U.diff(t, s) == 2 and U.diff(t, t) == 0
    ff = [
        sp.factor(g.subs({s: s0, t: t0}))
        for g in [*map(U.diff, (u, v, w)), R + 3 * (u + 1) * U]
    ]
    assert sp.groebner(ff, w, v, u, order="grevlex").contains(sp.Integer(1))
    L = sp.Symbol("L")
    P = sp.expand(R + z * U + L * C)
    sub = {v: 2 * u + sp.Rational(1, 3), s: s - 3 * w}
    assert P.diff(t, L) == -1
    lsol = P.diff(t).subs(sub) + L
    rows = [
        P.diff(w) - 3 * P.diff(s),
        P.diff(s),
        P.diff(v),
        P.diff(u) + 2 * P.diff(v),
        P.diff(z),
        P + 2 * L * C,
    ]
    G = [sp.expand(f.subs(sub).subs(L, lsol)) for f in rows]
    B = (t, s, w, z, u)
    wt = (3, 2, 2, 1, 1)

    def supp(n):
        if n < 0:
            return []
        return [
            (i, j, k, l, m)
            for i in range(n // 3 + 1)
            for j in range((n - 3 * i) // 2 + 1)
            for k in range((n - 3 * i - 2 * j) // 2 + 1)
            for l in range(n - 3 * i - 2 * j - 2 * k + 1)
            for m in range(n - 3 * i - 2 * j - 2 * k - l + 1)
        ]

    def weight(u):
        return sum(i * j for i, j in zip(wt, u))

    def equations(n):
        idx = {z: i for i, z in enumerate(supp(n))}
        for f in G:
            D = sp.Poly(f, *B).clear_denoms()[1].as_dict()
            for k in supp(n - max(map(weight, D))):
                yield {
                    idx[tuple(x + y for x, y in zip(j, k))]: int(v)
                    for j, v in D.items()
                }

    rows = list(equations(16))
    mon = supp(16)
    assert len(rows) == 4392 and len(mon) == 2730
    big = nmod_mat(len(rows), len(mon), prime)
    for i, row in enumerate(rows):
        for j, c in row.items():
            big[i, j] = c
    assert big.rank() == 2700
    degrees = [(*v0, 16 - weight(v0)) for v0 in mon]
    keep = [
        j
        for j, c in enumerate(degrees)
        if sum(c) - c[0] < 2 or sum(c) - c[1] < 7 or sum(c) - c[3] < 7
    ]
    assert len(keep) == 671 and (0, 0, 0, 0, 0) not in [mon[j] for j in keep]
    loc = {j: i for i, j in enumerate(keep)}
    nonzero = [row for row in rows if any(j in loc for j in row)]
    short = fmpz_mat(len(nonzero), len(keep))
    for i, row in enumerate(nonzero):
        for j, c in row.items():
            if j in loc:
                short[i, loc[j]] = c
    null, n = short.nullspace()
    assert n == 30 and (short * null).is_zero() and null.rank() == 30
    print("physical odd support: 2700+30 PASS", flush=True)


if __name__ == "__main__":
    rank_arc()
    physical_odd()
    first()
    exceptional()
    angular()
    small()
    large_w()
    unit(Fbase, (t, e, s, w, d, v, u, o))
    print("unit affine PASS")
