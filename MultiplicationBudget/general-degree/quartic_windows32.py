"""The real B and C windows over a fixed pure layer. Run with python -B.
Optional --labels FILE takes JSON [p,m,w,h,j,k,y2,y3,y4,y5,y6].
Use integers or quoted rationals. The output tests the limiting systems only.
"""

import argparse
import json
from pathlib import Path

import sympy as sp
from flint import fmpq as Q
from flint import fmpq_mpoly_ctx as Ring
from flint import fmpq_poly as Poly

names = [
    "L",
    "p",
    "q",
    "e",
    "b",
    "c",
    "n",
    "a",
    "beta",
    "f",
    "g",
    "v",
    "v0",
    "y2",
    "y3",
    "y4",
    "y5",
    "y6",
    "w",
    "h",
    "j",
    "k",
]
R = Ring.get(names)
idv = {name: i for i, name in enumerate(names)}
L, p, q, e, b, c, n, a, beta, f, g, v, v0, y2, y3, y4, y5, y6, w, h, j, k = R.gens()
Y = [y2, y3, y4, y5, y6]
zero, one = R.constant(0), R.constant(1)
d = (L - p) / 3
m = (L**2 - p**2) / 12 + 2 * y6 - q * q
D = [e, d, one]
H = [zero, zero, *Y, zero, one]
J = [k, j, h, w, m, p, 3 * one]


def add(*terms):
    return [
        sum((a * seq[i] for a, seq in terms if i < len(seq)), zero)
        for i in range(max(len(m[1]) for m in terms))
    ]


def mul(*terms):
    p = [one]
    for seq in terms:
        z = [zero] * (len(p) + len(seq) - 1)
        for i, x in enumerate(p):
            for j, y in enumerate(seq):
                z[i + j] += x * y
        p = z
    return p


def quo(f, g):
    r = f.copy()
    out = [zero] * (len(f) - len(g) + 1)
    assert g[-1] == 1
    for k in reversed(range(len(out))):
        x = r[k + len(g) - 1]
        out[k] = x
        for i, t in enumerate(g):
            r[k + i] -= t * x
    assert not any(r[len(g) - 1 :])
    return out, r[: len(g) - 1]


def sub(pol, **flags):
    return pol.compose(*(flags.get(n, v) for n, v in zip(names, R.gens(), strict=True)))


def cf(pol, var, power=1):
    col = idv[var]
    return R.from_dict(
        {(*mm[:col], 0, *mm[col + 1 :]): z for mm, z in pol.terms() if mm[col] == power}
    )


def solve(pol, var, slope):
    assert pol.degrees()[idv[var]] <= 1 and cf(pol, var) == slope
    return -cf(pol, var, 0) / slope


def Bmap():
    P = [c, b, q - d / 2, one]
    T, rem = quo(H, P)
    W, V = quo(T, D)
    M = add((one / 2, P), (one / 2, W))
    N = add((one / 2, P), (-one / 2, W))
    assert N[2] == q
    beta = rem[2]
    Y0 = add((1, mul(D, M, M)), (-1, mul(D, N, N)), (1, mul(V, P)), (beta, D))
    assert Y0[2:] == H[2:]
    GD = add((1, mul(M, M)), (-1, mul(N, N)), (1, [beta]), (q, V), (-2 * q, mul(D, N)))
    GM = add((2, mul(D, M)), (1, V))
    GN = add((1, V), (-2, mul(D, N)))
    row = add((1, GD), (1, mul([p / 2, one], GM)), (-1, J))
    return row, (GD, GM, GN, P)


def Cmap():
    M = [g, f, -d / 2, one]
    N = [zero, n, q]
    V = [v0, v]
    Y0 = add(
        (1, mul(D, M, M)), (-1, mul(D, N, N)), (a, mul(D, D)), (1, mul(D, V)), (beta, M)
    )
    rows = add((1, Y0), (-1, H))
    sol = {}
    for i, var, pivot in [
        (6, "f", 2),
        (5, "g", 2),
        (4, "a", 1),
        (3, "v", 1),
        (2, "v0", 1),
    ]:
        sol[var] = solve(sub(rows[i], **sol), var, pivot)
    assert not any(sub(i, **sol) for i in rows[2:])
    GD = add((1, mul(M, M)), (-1, mul(N, N)), (2 * a, D), (1, V), (-2 * q, mul(D, N)))
    GM = add((2, mul(D, M)), (1, [beta]))
    GN = add((-2, mul(D, N)))
    row = add((1, GD), (1, mul([p / 2, one], GM)), (-1, J))
    return [sub(i, **sol) for i in row], tuple(
        [sub(i, **sol) for i in F] for F in (GD, GM, GN, D)
    )


def divide(p, v):
    a, b = divmod(p, v)
    assert not b
    return a


def eliminate():
    U, Ju = Bmap()
    T, Jt = Cmap()
    assert not any(U[4:]) and not any(T[4:]) and U[3] == T[3]
    E = -2 * cf(U[3], "e", 0)
    assert U[3] * 2 == L * e - E

    def apply(z, k):
        v = max(int(z.degrees()[idv["e"]]), k)
        total = sum(cf(z, "e", j) * L ** (v - j) * E**j for j in range(v + 1))
        return divide(total, L ** (v - k))

    u0, u1, u2 = [apply(y, 0) for y in U[:3]]
    HH = cf(cf(u2, "c", 0), "b", 0)
    assert u2 == HH + q * ((2 * q + p) * b - 2 * c)
    F = cf(u1, "c", 0) + divide(cf(u1, "c"), 2 * q) * (u2 + 2 * q * c)
    G = q * cf(u0, "c", 0) + cf(u0, "c") * (u2 + 2 * q * c) / 2
    assert cf(F, "b", 2) == L / 2 and cf(G, "b", 3) == -q
    f1 = cf(F, "b")
    Delta = f1**2 - 2 * L * cf(F, "b", 0)
    C = -4 * apply(T[1] - d * T[2], 1)
    N = apply(T[2], 2)
    assert cf(N, "n", 2) == L**2
    assert cf(T[0] - e * T[2], "beta") == L / 2
    assert not C.derivative(idv["n"]) and not C.derivative(idv["beta"])
    assert cf(N, "n") ** 2 - 4 * L**2 * cf(N, "n", 0) == 4 * L**2 * (Delta - C / 2)
    G0, G1, G2 = [cf(G, "b", i) for i in range(3)]
    intercept = (
        q * (f1**3 + 3 * f1 * Delta)
        + L * G2 * (f1**2 + Delta)
        - L**2 * G1 * f1
        + L**3 * G0
    )
    slope = -q * (3 * f1**2 + Delta) - 2 * L * G2 * f1 + L**2 * G1
    assert not any(mm[2] % 2 for mm in Delta.monoms()) and not any(
        mm[2] % 2 for mm in C.monoms()
    )
    S = divide(-slope - q * C / 2, L**3)
    K_num = divide(intercept, q)
    assert not any(mm[2] % 2 for mm in S.monoms()) and not any(
        mm[2] % 2 for mm in K_num.monoms()
    )
    K_num += k * L**3
    assert not K_num.derivative(idv["k"])
    assert Ju[1][5] == Jt[1][5] == 2
    assert u1 == F - divide(cf(u1, "c"), 2 * q) * u2
    assert q * u0 == G - cf(u0, "c") * u2 / 2
    assert not T[2].derivative(idv["beta"])
    assert not C.derivative(idv["k"])
    assert sub(HH + 2 * S, q=zero) == 0
    assert sub(cf(u0, "c") - F.derivative(idv["b"]), q=zero) == 0
    E0, D0, K0, C0 = map(on_conic, (E, Delta, K_num, C))
    assert cf(F, "b").subs({0: 0}) == E.subs({0: 0}) / 2
    assert cf(D0, "L", 0) == cf(E0, "L", 0) ** 2 / 4
    for i in range(3):
        assert cf(C0, "L", i) == (8 - 6 * i) * cf(D0, "L", i)
    assert cf(K0, "L", 0) == cf(E0, "L", 0) ** 3 / 2
    assert cf(K0, "L", 1) == 3 * cf(E0, "L", 0) * cf(D0, "L", 1) / 2
    assert not cf(K0, "L", 2)
    chi = on_conic(S)
    for P, deg, lead in [
        (D0, 6, Q(7, 16)),
        (chi, 4, Q(1, 2)),
        (K0, 9, Q(31, 8)),
        (C0, 6, -19),
    ]:
        assert P.degrees()[0] == deg and cf(P, "L", deg) * 3**deg == lead
    assert 8370**2 > 3 * 4788**2
    print("Common conic, centered B equations and C discriminant checked")
    print("Leading coefficients, turn values and first three L coefficients checked")
    return E, F, G, Delta, S, K_num, C, N, HH, u0, u1, Ju, Jt


def on_conic(P):
    # a is now an independent symbol denoting mu.
    assert not P.derivative(idv["a"])
    assert all(int(mm[2]) % 2 == 0 for mm in P.monoms())
    return sum(
        (
            cf(P, "q", 2 * i) * (L**2 / 12 - a) ** i
            for i in range(int(P.degrees()[2]) // 2 + 1)
        ),
        zero,
    )


def determinant(mat):
    A = [row.copy() for row in mat]
    m = len(A)
    prev = Poly([1])
    sign = 1
    for j0 in range(m - 1):
        if not A[j0][j0]:
            row_id = next(i for i in range(j0 + 1, m) if A[i][j0])
            A[row_id], A[j0] = A[j0], A[row_id]
            sign = -sign
        pivot = A[j0][j0]
        for r in range(j0 + 1, m):
            for s in range(j0 + 1, m):
                A[r][s], err = divmod(pivot * A[r][s] - A[r][j0] * A[j0][s], prev)
                assert not err
        prev = pivot
    return sign * A[-1][-1]


def regular():
    for label, (U, cols), variables in [
        ("B", Bmap(), ["p", "L", "q", "e", "b", "c"]),
        ("C", Cmap(), ["p", "L", "q", "e", "n", "beta"]),
    ]:
        GD, GM, GN, GV = cols
        rows = [p, m, U[3] + w, U[2] + h, U[1] + j, U[0] + k]
        M = [[P.derivative(idv[flag]) for flag in variables] for P in rows]
        columns = [GD, [zero, *GD], GM, [zero, *GM], [zero, zero, *GM], GN, GV]
        T = [[seq[i] if i < len(seq) else zero for seq in columns] for i in range(1, 8)]
        weights = [1, 1, 1, 2, 2, 3, 2, 4, 5, 2, 3, 3, 4, 6, 5, 4, 3, 2, 3, 4, 5, 6]
        for P, r in [
            *zip(rows, range(1, 7)),
            *(
                (entry, n - i)
                for seq, n in zip(columns, (6, 7, 5, 6, 7, 5, 3 if label == "B" else 2))
                for i, entry in enumerate(seq)
            ),
        ]:
            assert all(
                sum(s * t for s, t in zip(mm, weights)) == r for mm in P.monoms()
            )
        move = {r: one if r in variables else zero for r in names}
        move["q"] = q
        Y = Poly([0, 1])

        def curve(P, Y=Y, move=move):
            return sum(
                (v * Y ** int(mm[2]) for mm, v in sub(P, **move).terms()), Poly()
            )

        ds = [determinant([[curve(P) for P in row] for row in H]) for H in (M, T)]
        rem = [v % (Y**2 - Q(1, 12)) for v in ds]
        assert all(rem)
        assert [v(1) for v in ds] == (
            [-Q(5, 2), -64] if label == "B" else [Q(7, 4), 128]
        )
        print(label, "ordinary and transverse determinant at q=1:", *[v(1) for v in ds])
        print(label, "remainders modulo q^2-1/12:", *rem)


def vertex(system):
    E, F, _, Delta, S, KN, C, *_ = system
    U, _ = Bmap()
    T, _ = Cmap()

    def origin(P):
        return sub(P, L=zero, q=zero)

    # At mu=0 set E(0)=F(0)=0. Use a as S(0).
    w0 = origin(U[3]) + w
    h0 = origin(U[2]) + h + 2 * a
    j0 = origin(U[1]) + j - 2 * p * a / 3

    def spc(P):
        return sub(P, w=w0, h=h0, j=j0)

    def along(P):
        return spc(sub(on_conic(P), a=zero))

    assert origin(E) == 2 * (w - w0)
    assert not spc(origin(E)) and not spc(origin(F))
    assert origin(U[1]).derivative(idv["j"]) == -1
    assert spc(origin(S)) == a and spc(origin(U[2])) == -2 * a
    assert not spc(origin(T[1] - d * T[2]))
    E1 = 5 * p * p / 36 + y6 / 3
    assert cf(along(E), "L", 1) == E1
    delta = cf(along(Delta), "L", 2)
    assert cf(along(C), "L", 2) == -4 * delta
    K0 = cf(along(KN), "L", 3)
    T2 = spc(origin(T[2]))
    T0 = spc(origin(T[0] - e * T[2]))
    assert sub(T2, e=E1 + q) == n * n + 3 * q * q / 4 - 3 * delta
    assert sub(T0, e=E1 + q) == K0 - k + 3 * delta * q - q**3
    print("The critical vertex gives a circle and the centered cubic")


def gate():
    X, t, A, B, W, V, g, alpha, beta = sp.symbols("X t A B W V g alpha beta")
    z = t * X
    Z = X**4 + alpha * X**2 + beta * X
    D = sp.expand(Z**2 + A * z * Z + B * z**2 * Z + g * z**3)
    M = sp.expand(
        Z**3
        + W * z * Z**2
        + V * z**2 * Z**2
        + (g + A * V + B * W - 2 * A * B) * z**3 * Z
    )
    a, b, c = [D.coeff(X, i) for i in (6, 5, 3)]
    d, f = [M.coeff(X, i) for i in (10, 9)]
    assert sp.expand(M.coeff(X, 7) - c - a * f - b * d + 2 * a * b) == 0
    assert (
        sp.expand(
            c
            - a * (f - b)
            - b * (d - a)
            + 2 * (d - a) * (f - b)
            - t**3 * (g + 4 * A * B - 3 * (A * V + B * W) + 2 * W * V)
        )
        == 0
    )
    print("Degree-seven slot and real fourth-product pivot checked")


def uni(P):
    out = Poly()
    for mm, c in P.terms():
        assert not any(mm[1:])
        out[int(mm[0])] = c
    return out


def sym(P, u):
    return sp.Poly.from_list(
        list(map(int, reversed(P.numer().coeffs()))), u, domain=sp.ZZ
    )


def values(system, labels):
    assert len(labels) == 11
    P, M, W, H, J, K, *ys = labels
    mu = M + P * P / 12 - 2 * ys[-1]
    flags = {
        v: one * t
        for v, t in zip(
            ["p", "w", "h", "j", "k", "y2", "y3", "y4", "y5", "y6", "a"],
            [P, W, H, J, K, *ys, mu],
            strict=True,
        )
    }
    return (mu, *(uni(sub(on_conic(g), **flags)) for g in system[3:7]))


def outside(P, border, closed):
    # Pair L with -L, then count roots in the single variable L^2.
    neg = Poly([v * (-1) ** i for i, v in enumerate(P.coeffs())])
    r = P * neg
    assert r and not any(r.coeffs()[1::2])
    r = Poly(r.coeffs()[::2])
    if closed and not r(border):
        return True
    while not r(border):
        r = r // Poly([-border, 1])
    return bool(sym(r, sp.Symbol("z")).count_roots(sp.Rational(str(border)), sp.oo))


def has_real_solution(system, labels):
    k0 = labels[5]
    mu, Delta, S, KN, Phi = values(system, labels)
    if mu < 0:
        return True
    X = Poly([0, 1])
    q2 = X**2 / 12 - mu
    rn = q2 * (KN - X**3 * k0) ** 2 - Delta * ((S * X**3) ** 2 + q2 * Phi**2 / 4)
    r0, rem = divmod(rn, 8 * X**3)
    assert not rem
    r1 = -Delta * S * Phi / 8
    norm = r0**2 - q2 * r1**2
    assert norm.degree() == 34
    if outside(norm, 12 * mu, False):
        return True
    if outside(Phi, 12 * mu, mu > 0):
        return True
    if mu > 0:
        return False
    delta = Delta[2]
    assert not Delta[0] and not Delta[1] and delta >= 0
    assert not any(KN[i] for i in range(3))
    return (KN[3] - k0) ** 2 <= 4 * delta**3


def special_guard(system):
    # Set d=1, q=u/2, using q itself for u and a for the signed radical.
    _, F, _, Delta, _, _, _, _, H0, _, _, cols, _ = system
    point = dict.fromkeys(names, zero)
    point.update(L=3 * one, q=q / 2)
    assert sub(Delta, **point) == (q**4 - q**2 + 1) / 16
    b0 = (a / 4 - sub(cf(F, "b"), **point)) / 3
    cnum = q * q * b0 / 2 + sub(H0, **point)
    point.update(b=b0, e=(7 + q * q) / 12, c=c)
    assert sub(system[0], **point) == 3 * point["e"]
    gd, gm, gn, gv = cols
    # Determinant by column expansion on subsets of the seven rows.
    vals = {0: one}
    for col in (gd, [zero, *gd], gm, [zero, *gm], [zero, zero, *gm], gn, gv):
        new = {}
        base = [sub(entry, **point) for entry in col]
        for mask, p in vals.items():
            for i, bv in enumerate(base[1:8]):
                if bv and not mask & (1 << i):
                    key = mask | (1 << i)
                    new[key] = (
                        new.get(key, zero)
                        + (-1) ** ((mask >> (i + 1)).bit_count()) * p * bv
                    )
        vals = new
    det = vals[127]
    assert det.degrees()[idv["c"]] == 2
    det = sum(cf(det, "c", i) * q ** (2 - i) * cnum**i for i in range(3))
    H = q**4 - q * q + 1
    det = sum(
        cf(det, "a", i) * H ** (i // 2) * a ** (i % 2)
        for i in range(1 + int(det.degrees()[idv["a"]]))
    )
    norm = cf(det, "a", 0) ** 2 - H * cf(det, "a") ** 2
    poly = uni(sub(norm, L=one * L, q=L))
    test = sym(poly, sp.Symbol("s"))
    s = test.gens[0]
    factor = test.exquo(sp.Poly((s - 1) ** 8, s))
    assert factor.degree() == 18 and factor.count_roots(0, 1) == 0
    print("B transverse determinant has no zero on either sheet for 0<u<1")


def regular_window(system):
    mu, D, S, K, C = values(system, list(map(Q, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0])))
    X = Poly([0, 1])
    t = X**2
    assert mu == 1 and D(3 * X) == t * (7 * t**2 - 20 * t + 16) / 16
    assert S(3 * X) == (t - 1) ** 2 / 2 and C(3 * X) == -t * (19 * t**2 - 20 * t + 4)
    assert K(3 * X) == X**3 * (31 * t**3 - 96 * t**2 + 90 * t - 16) / 8
    u = sp.Symbol("u")
    H = u**4 - u**2 + 1
    A = (2 * u**6 + 27 * u**4 - 24 * u**2 + 23) / (27 * (3 - u * u) ** 3)
    B = (27 - 50 * u + 54 * u * u - 28 * u**3 + 27 * u**4 - 2 * u**5) / (
        27 * u * (3 - u * u) ** 3
    )
    x = 4 / (3 - u * u)
    assert not sp.cancel(A - (31 * x**3 - 96 * x**2 + 90 * x - 16) / 216)
    assert not sp.cancel(
        B - ((x - 1) ** 2 / u - (19 * x**2 - 20 * x + 4) / 54) / (3 - u * u)
    )
    for val in [A, B, (H * B**2 - A**2) / (u - 1) ** 4]:
        num, den = sp.cancel(val).as_numer_denom()
        assert sp.Poly(num, u).count_roots(0, sp.Rational(7, 4)) == 0
        assert val.subs(u, sp.Rational(1, 2)) > 0
    assert H.subs(u, 1) == 1 and A.subs(u, 1) == B.subs(u, 1)
    P = A.diff(u)
    M = sp.cancel(B.diff(u) * H + B * H.diff(u) / 2)
    critical = sp.Poly(
        sp.cancel(9 * u**4 * (3 - u * u) ** 8 * (M * M - H * P * P) / (u - 1) ** 3),
        u,
        domain=sp.QQ,
    )
    assert (
        critical.degree() == 17
        and critical.is_irreducible
        and critical.count_roots(0, 2) == 1
    )
    lo, hi = (
        sp.Rational(5562729889175357021395264, 10**25),
        sp.Rational(5562729889175357021395265, 10**25),
    )
    assert critical.eval(lo) * critical.eval(hi) < 0
    for expr, sign in ((P, 1), (M, -1)):
        f, g = sp.cancel(expr).as_numer_denom()
        assert expr.subs(u, lo) * sign > 0 and not sp.Poly(f * g, u).count_roots(lo, hi)
    # Evaluate the critical value in Q[u]/critical by eliminating sqrt(H).
    num, den = sp.cancel(A - B * M / P).as_numer_denom()
    inv = sp.invert(sp.Poly(den, u, domain=sp.QQ), critical)
    value = sp.rem(sp.Poly(num, u, domain=sp.QQ) * inv, critical)
    assert value.degree() == 16
    for val, sgn in [
        (sp.Rational(757312606859426, 10**16), 1),
        (sp.Rational(757312606859427, 10**16), -1),
    ]:
        assert (num / den - val).subs(u, lo) * sgn > 0
        assert not sp.Poly((num - val * den) * den, u).count_roots(lo, hi)
    print(
        "Degree-17 upper endpoint strictly between 0.0757312606859426 and 0.0757312606859427"
    )
    special_guard(system)


def vertex_window(system):
    mu, D, S, K, C = values(system, list(map(Q, [0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0])))
    X = Poly([0, 1])
    t = X**2
    assert not mu and D(3 * X) == t * (7 * t**2 / 16 + 9)
    assert C(3 * X) == -t * (19 * t**2 + 36) and S(3 * X) == (t**2 + 3) / 2
    assert K(3 * X) == 27 * X**3 * t * (Q(9, 4) + 31 * t**2 / 216)
    # In s=d^2, bound the radical coefficient by 1733/1000 from above.
    s = sp.Symbol("s")
    k0 = s * (sp.Rational(9, 4) + 31 * s**2 / 216)
    rad = (9 + 7 * s**2 / 16) * ((3 + s**2) / sp.sqrt(3) - (19 * s**2 + 36) / 54) ** 2
    lower = sp.Poly(
        sp.expand(rad - (k0 - 2) ** 2).subs(sp.sqrt(3), sp.Rational(1733, 1000)), s
    )
    assert lower.nth(0) > 0 and lower.count_roots(0, sp.oo) == 0
    assert sp.simplify((k0 + 2).subs(s, 3) ** 2 - rad.subs(s, 3)) > 0
    print("Critical half-open interval at h=3 checked")


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ap = argparse.ArgumentParser()
    ap.add_argument("--labels", type=Path)
    args = ap.parse_args()
    system = eliminate()
    regular()
    vertex(system)
    gate()
    regular_window(system)
    vertex_window(system)
    for m0, h0, k0, expected in [
        (1, 0, Q(1, 32), False),
        (1, 0, 0, True),
        (1, 0, Q(1, 10), True),
        (0, 3, 3, False),
        (0, 3, 2, True),
        (0, 3, 4, True),
        (-1, 0, 0, True),
    ]:
        labels = list(map(Q, [0, m0, 0, h0, 0, k0, 0, 0, 0, 0, 0]))
        assert has_real_solution(system, labels) == expected
    print("Seven test cases including k=1/32 passed")
    if args.labels:
        data = json.loads(args.labels.read_text(encoding="utf-8-sig"))
        assert len(data) == 11 and all(type(k) in (int, str) for k in data)
        print(
            "Simplified B or C real solution:",
            has_real_solution(system, [Q(str(x)) for x in data]),
        )
    print("PASS")


if __name__ == "__main__":
    main()
