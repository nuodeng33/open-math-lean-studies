"""Monomial full B system and the unit-flag denominators over F_65521.

python b_monomial.py                 # reproduce all five exact msolve calls
python b_monomial.py --emit DIR      # generate only, including small arithmetic tests
python b_monomial.py --check DIR     # compare the generated inputs and inspect solver outputs
"""

import argparse
import hashlib
import os
import shlex
import subprocess
import tempfile
from itertools import combinations
from math import lcm
from pathlib import Path

import sympy as sp
from flint import fmpq_mpoly_ctx

PRIME = 65521
DIGEST = "77286ffb8eb0f738a128f2198a6a7bf0b337b83f80382b0b64c39ba23077ef32"


def data(polys, order, ctx, integral=False):
    def ff(pol):
        cs = pol.to_dict()
        den = lcm(*(int(val.q) for val in cs.values()))
        assert den % PRIME
        if integral:
            clean = pol * den
            assert max(abs(int(c)) for c in clean.to_dict().values()) < 2**31
        else:
            clean = ctx.from_dict(
                {
                    m: (int(v.p) * pow(int(v.q), -1, PRIME)) % PRIME
                    for m, v in cs.items()
                }
            )
        return str(clean).replace(" ", "")

    return (
        ",".join(order) + "\n" + str(PRIME) + "\n" + ",\n".join(map(ff, polys)) + "\n"
    ).encode()


def rational(rows):
    from itertools import combinations_with_replacement

    from flint import fmpz_mat, nmod_mat

    def mlist(N):
        for k in range(N + 1):
            for cmb in combinations_with_replacement(range(5), k):
                yield tuple(cmb.count(j) for j in range(5))

    support = []
    for p0 in rows:
        den = lcm(*(int(a.q) for a in p0.to_dict().values()))
        assert all(not any(m[n] for n in (4, 5, 6, 7, 9)) for m in p0.to_dict())
        support.append(
            {
                tuple(m[n] for n in (0, 1, 2, 3, 8)): int(a * den)
                for m, a in p0.to_dict().items()
            }
        )
    pool = list(mlist(10))
    index = {m: j for j, m in enumerate(reversed(pool))}
    eqs = [
        {index[tuple(a + b for a, b in zip(m, k))]: v for k, v in row.items()}
        for row in support
        for m in mlist(10 - max(sum(k) for k in row))
    ]
    print("rational c certificate", len(eqs), len(pool), flush=True)
    assert len(eqs) == 4083 and len(pool) == 3003
    mat = nmod_mat(len(eqs), len(pool), PRIME)
    for i, rr in enumerate(eqs):
        for j, val in rr.items():
            mat[i, j] = val % PRIME

    def piv(M):
        rr, rank = M.rref(inplace=True)
        res = []
        k = 0
        for j in range(rank):
            while not rr[j, k]:
                k += 1
            res.append(k)
            k += 1
        return res

    selected = piv(mat.transpose())
    columns = piv(mat)
    assert columns[-1] == len(pool) - 1 and len(selected) == len(columns) == 2804
    del mat
    k = len(selected)
    M = fmpz_mat(k, k)
    Y = fmpz_mat(k, 1)
    Y[k - 1, 0] = 1
    cm = {a: j for j, a in enumerate(columns)}
    for j, i in enumerate(selected):
        for c, val in eqs[i].items():
            if c in cm:
                M[cm[c], j] = val
    z = M.solve(Y)
    den = lcm(*(int(s.q) for s in z.entries()))
    check = [0] * len(pool)
    for j, i in enumerate(selected):
        coef = int(z[j, 0] * den)
        for c, val in eqs[i].items():
            check[c] += val * coef
    print(
        "constant isolation, terms and bits",
        sum(bool(x) for x in z.entries()),
        den.bit_length(),
        flush=True,
    )
    assert check == [0] * (len(pool) - 1) + [den]


def systems():
    names = list("uvwdsetonz")
    ctx = fmpq_mpoly_ctx.get(names)
    u, v, w, d, s, e, t, o, n, z = ctx.gens()
    Z = ctx.constant(0)
    O = ctx.constant(1)
    A = 2
    B = 2
    k = -3
    l = -3
    h = 40
    chi = 10
    P = [t, e, s, o + k * d + l * (v - 2 * k * u), w, d, v, -2, u, -1, -1, 0, 1]

    def weight(i, j):
        return n if i % 2 and j % 2 else 1

    def div(X, m):
        Y = [O]
        for i in range(1, m + 1):
            Y.append(
                (X[i] if i < len(X) else Z)
                - sum(
                    weight(j, i - j) * Y[i - j] * P[12 - j]
                    for j in range(1, min(i, 12) + 1)
                )
            )
        return Y

    Q = div([1], 29)
    M = div(Q, 17)
    alpha = M[9] / 40
    D = [
        0,
        M[7] - alpha * (B - l),
        M[6] - alpha * (A - k),
        chi,
        M[4] - alpha,
        B,
        A,
        0,
        1,
    ]

    def mul(X, Y, i):
        return sum(
            weight(j, i - j) * X[j] * Y[i - j]
            for j in range(max(0, i + 1 - len(Y)), min(i + 1, len(X)))
        )

    def G(i):
        return Q[20 - i] - mul(P, D, i) - alpha * mul(D, D, i)

    E = [0, G(9) - G(12) * P[9], G(10) - G(12) * P[10]]

    def GG(i):
        return G(i) - G(12) * P[i] - mul(E, D, i)

    def C(i):
        return mul(D, [0, l, k, 0, 1], i) - P[i]

    def proj(F):
        return [F(i) - ai * F(8) for i, ai in [(6, A), (5, B), (3, chi)]]

    C6, C5, C3 = proj(C)
    W6, W5, W3 = proj(GG)
    o0 = 2 * A * k * k * l - B * l * l * n - chi * k * k
    assert GG(7) == M[13] + k * M[11] + l * M[10] + (o - o0) * alpha
    F = [
        Q[21],
        Q[22],
        Q[23],
        Q[25],
        Q[26] - 3 * Q[24],
        Q[27] - 3 * Q[24],
        Q[29] - 18 * Q[24],
        GG(7),
        W6 - z * C6,
        W5 - z * C5,
        W3 - z * C3,
    ]

    assert alpha == (22 + 2 * n - o) / 20
    assert h == 40
    yield "mono1", data(F, "undovwsetz", ctx, True)
    # Omega: the three entries of the proportionality vector vanish.
    u0 = (o * 3 + n * 14 + 34) / 120
    v0 = 2 * u0 - n + O / 3
    d0 = 2 * u0 - 3

    def sh(ff):
        return ff.compose(u0, v0, w, d0, s, e, t, o, n, z)

    assert all(not sh(f0) for f0 in (C6, C5, C3))
    base = [sh(f0) for f0 in F[:8]]

    yield "monoom2", data(base, "nowset", ctx)
    # c pole, now descending polynomial order.
    D = [1, 0, 2, 2, u, 10, v, d, w]
    # M(t)=D^{-1/2} obeys D M' + D'M/2=0
    M = [O]
    for i in range(1, 18):
        M.append(
            -sum(
                (2 * i - j) * weight(i - j, j) * D[j] * M[i - j]
                for j in range(1, min(9, i + 1))
            )
            / (2 * i)
        )
    rows = [M[i] for i in (13, 14, 15, 17)]
    P = M[:13]

    def arr(a, b):
        return [mul(a, b, i) for i in range(len(a) + len(b) - 1)]

    DMM = arr(D, arr(P, P))

    def vec(h):
        DD = arr(D, D)
        r = [-DMM[16 + i] - DD[i] * h for i in range(17)]
        f = [Z] * 5
        for i in (0, 2, 3, 4):
            f[i] = r[i] - mul(f, P, i)
        for i in range(17):
            r[i] -= mul(f, P, i)
        return r

    R = vec(0)
    R1 = vec(1)
    assert R1[5] - R[5] == -40
    mu = R[5] / 40
    R = [x + mu * (y - x) for x, y in zip(R, R1)]

    # r_10,r_9,r_7: W4(D-P), W2 D, W1 D
    def project(a):
        r = R.copy()
        for i in range(4, 17):
            r[i] -= a * ((D[i - 4] if i - 4 < len(D) else Z) - P[i - 4])
        for i in (6, 7):
            k0 = r[i]
            for j in range(len(D)):
                r[i + j] -= k0 * weight(j, i - 4) * D[j]
        return r

    U, V = project(0), project(1)
    assert V[9] - U[9] == 0
    rows.append(U[9])
    a0 = [U[j] - U[8] * D[j - 8] for j in (10, 11, 13)]
    a1 = [V[j] - V[8] * D[j - 8] - x for j, x in zip((10, 11, 13), a0)]
    for i, j in combinations(range(3), 2):
        rows.append(a1[i] * a0[j] - a1[j] * a0[i])

    rational(rows)
    yield "monoc2", data(rows, "nuvdw", ctx)


def angles():
    ctx = fmpq_mpoly_ctx.get(tuple("uxywseto"))
    u, x, y, w, s, e, t, o = ctx.gens()
    O = ctx.constant(1)
    Z = ctx.constant(0)
    beta = O * 8 / 5
    L = t**2 + (4 * u**3 - 6 * u * w) * t - w**3 + 6 * u**2 * w**2 - 5 * u**4 * w + u**6
    H = (
        (3 * w * u - 2 * u**3) * u * t
        + u * w**3
        - 4 * u**3 * w**2
        + 3 * u**5 * w
        - 4 * u**7 / 7
    )
    N = 2 * t * u**4 - 2 * w * u**5 + 6 * u**7 / 7
    g1 = 4 * t * u**3 + w**3 - 5 * w * u**4 + 2 * u**6
    g2 = -3 * t * u**2 + 4 * w * u**3 - 2 * u**5
    m11 = 2 * (-3 * t * w + 6 * t * u**2 + 6 * w**2 * u - 10 * w * u**3 + 3 * u**5)
    m12 = -6 * t * u - 3 * w**2 + 12 * w * u**2 - 5 * u**4
    m22 = 2 * (t - 3 * u * w + 2 * u**3)
    F = (
        H
        + o * L
        + beta
        * (
            N
            + g1 * (x + y)
            + g2 * (s + e)
            + x * y * m11
            + (x * e + y * s) * m12
            + s * e * m22
        )
    )
    G = [F.derivative(i) for i in range(7)] + [
        3 * (2 * beta * x * y + 2 * o * u - u**2) - 2 * o**2
    ]

    yield "ang1", data([p.compose(O, x, y, w, s, e, t, o) for p in G], "xywseto", ctx)
    yield "ang0", data([p.compose(Z, x, y, O, s, e, t, o) for p in G], "xyseto", ctx)


pmod = PRIME


def check_mod(rows, variables):
    from sympy import Poly, groebner

    out = groebner(
        [Poly(z, *variables).clear_denoms()[1].as_expr() for z in rows],
        *variables,
        order="grevlex",
        modulus=pmod,
    )
    assert list(out) == [1], out


def haxis():
    u, w, s, e, t, r, j = sp.symbols("u w s e t r j")
    c = sp.Rational
    f = 7 * u**4 - 6 * u**2 * w - 3 * w**2
    F = (
        c(33, 2) * u**6
        - 17 * u**4 * w
        - c(9, 2) * u**2 * w**2
        + w**3
        - 5 * u**3 * t
        + s * (4 * u**5 - 5 * u**3 * w)
        + e * f
        + 2 * s * e * t
        + r * (-17 * u**3 - c(9, 2) * u**2 * s + 8 * u * w - 5 * u * e + t + 3 * w * s)
        + c(11, 10) * r * (r + j)
        + j * (c(4, 3) * u**3 + 3 * u**2 * s + 8 * u * w + t + 3 * w * s - s**3 / 3)
    )
    Fy = (
        24 * u**5
        - 8 * u**3 * w
        - 24 * u * w**2
        + s * f
        - 6 * t * (u**2 + w)
        + r * (-25 * u**2 - 15 * u * s - 5 * w - 3 * s**2)
    )
    eq = [F] + [F.diff(i) for i in [u, w, s, e, t]] + [Fy]
    for ss in ({u: 1}, {u: 0, w: 1}):
        check_mod(
            [z.subs(ss) for z in eq], [q for q in (e, r, j, s, t, w, u) if q not in ss]
        )
    print("two h-axis systems PASS")
    x = sp.symbols("x")
    H = (
        -(s**3) / 3
        + 3 * s * x * x * (u**2 + w)
        + e * x * f
        + 4 * u**3 * x**3 / 3
        + 8 * u * w * x**3
        + t * (2 * s * e + x**3)
    )
    check_mod(
        [H.diff(v0).subs({x: 1, s: c(1, 6), e: -3}) for v0 in (u, w, s, e, x)],
        [u, w, t],
    )
    print("theta-axis secondary PASS")


def collapse():
    f, h = sp.symbols("f h")
    P = -(f**3) * h**2 - f**2 * h**3 - 8 * f**2 * h**2 + 40 * f * h + 30 * (f + h) + 24
    Q = 9 * f**2 + 5 * f * h + 45 * f + 15 * h + 60
    assert (
        sp.hessian(
            9 * f**2
            + 5 * f * h
            + 45 * f * sp.Symbol("u")
            + 15 * h * sp.Symbol("u")
            + 60 * sp.Symbol("u") ** 2,
            (f, h, sp.Symbol("u")),
        ).det()
        % pmod
    )
    check_mod([P, P.diff(f), P.diff(h)], [f, h])
    check_mod([P, Q, P.diff(f) * Q.diff(h) - P.diff(h) * Q.diff(f)], [f, h])
    print("collapse pair PASS")


def plane():
    z = sp.Symbol("z")
    k = 20 * z**2 - 440 * z + 143
    j = -715 * z / 3 + 8305 * z**2 / 6 - 1210 * z**3 / 3
    check_mod([k, j], [z])
    print("R=b alignment excluded PASS")


def extra_supports():
    from b_growth import head, sub, u, v, w, zero
    from b_hzero import Ga, Ja, Pa, Qa, top
    from b_theta_weights import F as F0
    from b_theta_weights import bx

    for index in [0, 1]:
        poly = bx(F0, index)
        a = [2, 3, 2, 4, 5, 4, 6, 2]
        c = [1, 1, 1, 2, 2, 2, 3, 1]
        assert top(poly, a)[0] == 15 and top(poly, c)[0] <= 7
        block = head(poly, a, 15)
        assert block == sub(block, r=zero, chi=zero)
    X = v
    f = 7 * u**4 - 6 * u**2 * w - 3 * w**2
    tabs = (Ga, Qa, Pa, Ja)
    expected = (
        -(X**3),
        -3 * X**2 * (u**2 + w),
        X * f,
        -4 * u**3 * X**3 / 3 - 8 * u * w * X**3,
    )
    ww0 = [1, 2, 0, 2, 0, 0, 0, 1]
    ww1 = [2, 3, 1, 4, 0, 0, 0, 2]
    for pol, term, d0, d1, dk in zip(
        tabs, expected, (6, 6, 6, 9), (9, 10, 11, 15), (4, 4, 4, 7)
    ):
        z0 = bx(pol, 1)
        assert top(z0.derivative(2), ww0)[0] <= dk
        assert top(z0, ww0)[0] <= d0 and top(z0, ww1)[0] <= d1
        assert head(head(z0, ww0, d0), ww1, d1) == term
    assert top(bx(Pa, 1).derivative(2), [2, 3, 2, 4, 0, 0, 0, 2])[0] <= 7
    print("unit flag: both theta supports and secondary terms PASS")


def inspect(path):
    raw = "".join(
        line.strip()
        for line in path.read_text().splitlines()
        if not line.startswith("#")
    )
    assert raw == "[1]:", raw[:120]


def run(dest, mode):
    for name, blob in [*systems(), *angles()]:
        if name == "mono1":
            code = hashlib.sha256(blob).hexdigest()
            assert code == DIGEST
            print("input SHA-256", code, flush=True)
        inp = dest / (name + ".in")
        out = dest / (name + ".out")
        if mode == "check":
            assert inp.read_bytes() == blob
        else:
            inp.write_bytes(blob)
        if mode == "solve":
            exe = shlex.split(os.environ.get("MSOLVE_CMD", "msolve"))
            args = [
                "-v",
                "2",
                "-c",
                "0",
                "-d",
                "4",
                "-t",
                "2" if name == "mono1" else "1",
                "-g",
                "1",
            ]
            if name == "mono1":
                args += ["-l", "1", "-m", "8000"]
            subprocess.run(
                exe + args + ["-f", inp.as_posix(), "-o", out.as_posix()], check=True
            )
        if mode != "emit":
            inspect(out)
            print(name, "unit ideal PASS")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    g = ap.add_mutually_exclusive_group()
    g.add_argument("--emit", type=Path)
    g.add_argument("--check", type=Path)
    args = ap.parse_args()
    plane()
    extra_supports()
    collapse()
    haxis()
    if args.emit:
        args.emit.mkdir(exist_ok=True)
        run(args.emit, "emit")
    elif args.check:
        run(args.check, "check")
    else:
        with tempfile.TemporaryDirectory(dir=Path.cwd(), prefix="b-monomial-") as tmp:
            run(Path(tmp).relative_to(Path.cwd()), "solve")
