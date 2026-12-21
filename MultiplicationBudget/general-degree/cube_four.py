"""Branch-II calculation in the nonzero fourth-slot charts, needs cube_macro.py."""

import sympy as s

from cube_macro import A, E, even14

if not __debug__:
    raise RuntimeError("enable assertions")


d, e, p, q, w, t, Y, N, V = s.symbols("d e p q w t Y N V")
x, y = s.symbols("x y")
Y1 = {2: Y, 3: N, 5: V}
u = (Y - 3 * d) / 4
v = (N - 3 * e) / 4
a = u * v + (V - Y * N + 3 * d * e) / 4
R = {2: u, 3: v, 4: p, 5: a, 6: q, 7: w, 8: t}


def rm(z):
    return s.Poly(z, d, e, q, w, Y, N, V).terms()


def trunc(z):
    out = 0
    for (i, j, k, ell, m, n, v), c in rm(z):
        if i + k + m + v <= 1 and j + ell + n + v <= 1:
            out += c * d**i * e**j * q**k * w**ell * Y**m * N**n * V**v
    return s.expand(out)


def low_power(F, r):
    out = [1]
    for n in range(1, 18):
        out.append(
            trunc(sum(((r + 1) * i - n) * F[i] * out[n - i] for i in F if i <= n) / n)
        )
    return out


F = low_power(Y1, s.Rational(1, 3))
M = low_power(R, -s.Rational(1, 3))
L = low_power(R, -s.Rational(4, 3))


def prod_low(M, n):
    return trunc(sum(F[n - i] * M[i] for i in range(n + 1)))


E0 = [prod_low(M, i) for i in (14, 15, 13, 17)] + [
    trunc(prod_low(L, 9) + d * prod_low(L, 7) + e * prod_low(L, 6))
]

C = 6 * (6 * t - 7 * p**2)
B = 35 * p**3 - 63 * p * t
a, b = s.symbols("a b")
pars = {
    d: Y / 11 + C * a,
    e: N / 11 + C * b,
    q: Y * p / 11 + B * a,
    w: N * p / 11 + B * b,
}
G = [s.expand(z.subs(pars)) for z in E0[2:]]
Par = s.Matrix([s.factor(z.coeff(a).coeff(b)) for z in G])
Nuc = s.Matrix([s.factor(z.coeff(V)) for z in G])
# corrected d,q choose additional d3,q3. Need particular via coefficient C or B
EE = s.expand(even14.subs({d: C * a, q: B * a}))
q3 = s.cancel(-EE.coeff(a, 3) / s.diff(even14, q).subs({q: 0, d: 0}))
# A₂ correction of M15, e,w force Y3=1
oddprime = A * s.Matrix([p**0 / s.Integer(11), p / 11, 1])
w2 = s.cancel(
    -s.expand(oddprime[1].subs({d: C * a, q: B * a})).coeff(a, 2)
    / A[1, 1].subs({d: 0, q: 0})
)
# leading A3Y3 term
Uraw = (A * s.Matrix([1 / s.Integer(11), p / 11 + w2 * a**2, 1])).subs(
    {d: C * a, q: B * a + q3 * a**3}
)
U3 = s.Matrix([s.factor(s.expand(z).coeff(a, 3)) for z in [Uraw[k] for k in [0, 2, 3]]])
# D³: M14, M15 solve q2, w3
P = s.expand(E[1].subs({e: C * b, w: B * b, d: 0, q: 0}))
q2 = s.cancel(-P.coeff(b, 2) / s.diff(even14, q).subs({q: 0, d: 0}))
D3 = s.Matrix(
    [
        s.factor(s.expand(z.subs({e: C * b, w: B * b, d: 0, q: q2 * b**2})).coeff(b, 3))
        for z in [E[k] for k in [0, 3, 4]]
    ]
)


eps = s.Symbol("eps")
gam, z, r, uu = s.symbols("gam z r uu")


# truncated series by eps grades
def mon(*pairs):
    return dict(zip(pairs[::2], pairs[1::2]))


def add(*arr):
    out = {}
    for z0 in arr:
        for j, k in z0.items():
            out[j] = out.get(j, 0) + k
    return out


def mul(*arr):
    out = {0: s.Integer(1)}
    for z0 in arr:
        tmp = {}
        for i, f in out.items():
            for j, g in z0.items():
                if i + j <= 15:
                    tmp[i + j] = tmp.get(i + j, 0) + f * g
        out = tmp
    return out


def sc(F, c):
    return {i: c * k for i, k in F.items()}


# X-polynomial with graded entries
def padd(*arr):
    out = {}
    for ff in arr:
        for i, g in ff.items():
            out[i] = add(out.get(i, {}), g)
    return out


def pmul(*arr):
    out = {0: mon(0, 1)}
    for ff in arr:
        tmp = {}
        for i, g in out.items():
            for j, ell in ff.items():
                tmp[i + j] = add(tmp.get(i + j, {}), mul(g, ell))
        out = tmp
    return out


def pscale(F, c):
    return {i: sc(j, c) for i, j in F.items()}


def expansion(F, c):
    out = [mon(0, 1)]
    for n in range(1, 22):
        out.append(
            add(
                *(
                    sc(mul(F[i], out[n - i]), ((c + 1) * i - n) / n)
                    for i in F
                    if i and i <= n
                )
            )
        )
    return out


def simple(y):
    return {i: s.factor(z0) for i, z0 in y.items() if z0 != 0}


def setup(mode, p0=1):
    ss = {p: p0}
    if mode == 1:
        d = mon(2, C * a, 6, Y / 11)
        e = mon(9, N / 11, 13, C * b)
        q = mon(2, B * a, 6, Y * p / 11 + q3 * a**3)
        w = mon(9, N * p / 11, 13, B * b + w2 * a**2 * N)
    else:
        d = mon(6, Y / 11, 10, C * a)
        e = mon(5, C * b, 9, N / 11)
        q = mon(6, Y * p / 11, 10, B * a + q2 * b**2)
        w = mon(5, B * b, 9, N * p / 11)
    d, e, q, w = ({j: s.cancel(v.subs(ss)) for j, v in F.items()} for F in (d, e, q, w))
    Y0 = mon(6, Y)
    N0 = mon(9, N)
    V0 = mon(15, 10 * Y * N / 11 + gam)
    u = sc(add(Y0, sc(d, -3)), s.Rational(1, 4))
    v = sc(add(N0, sc(e, -3)), s.Rational(1, 4))
    W3 = add(
        mul(u, v), sc(add(V0, sc(mul(Y0, N0), -1), sc(mul(d, e), 3)), s.Rational(1, 4))
    )
    U = add(u, sc(d, -2))
    D = add(v, sc(e, -2))
    h = add(W3, sc(mul(u, e), -1), sc(mul(v, d), -1), sc(mul(d, e), 2))
    psi = {4: mon(0, 1), 2: add(u, sc(d, -1)), 1: add(v, sc(e, -1))}
    L = {4: mon(0, 1), 2: d, 1: e}
    R = {
        8: mon(0, 1),
        6: u,
        5: v,
        4: mon(0, s.Integer(p0)),
        3: W3,
        2: q,
        1: w,
        0: mon(0, t),
    }
    F = {8 - i: j for i, j in R.items()}
    a1 = expansion(F, -s.Rational(1, 3))
    a2 = expansion({2: Y0, 3: N0, 5: V0}, s.Rational(1, 3))
    M = {12 - j: add(*(mul(a1[k], a2[j - k]) for k in range(j + 1))) for j in range(22)}
    V = expansion(F, -s.Integer(1))

    def res(F):
        return add(*(mul(F[j], V[j - 7]) for j in F if j >= 7))

    c = add(M[8], mon(0, -p0), sc(mul(d, u), -1))
    W = {**L, 0: c}
    K = padd(
        {j: k for j, k in M.items() if 0 <= j <= 6},
        pscale({j: k for j, k in pmul(R, W).items() if j <= 6}, -1),
    )
    i = K[6]
    j = K[5]
    det = add(mul(U, j), sc(mul(D, i), -1))
    rnum = add(mul(U, j), mul(D, i))
    J = res(pmul(K, K))
    F0 = pscale(pmul(R, {j: k for j, k in M.items() if j < 0}), 3)
    sharp = padd({c0: F0[c0] for c0 in (4, 2, 1)}, pscale(psi, uu))
    znum = res(pmul(sharp, K))
    H = padd(R, pscale(psi, -r), {2: i, 1: j})
    vv = pscale(padd(sharp, pscale(L, -z * z)), s.Rational(1, 2))
    kp = padd(K, pscale(W, 2 * z))
    low = padd(
        pmul(vv, L), pscale(padd(pmul(W, kp), pscale(pmul(H, {2: i, 1: j}), -1)), z)
    )
    low = padd(low, pscale(pmul(H, {0: low[8]}), -1))
    b1 = add(mul(i, low[5]), sc(mul(j, low[6]), -1))
    vals = [h, det, rnum, J, F0[-1], znum, b1]
    for F in vals:
        for j0, v0 in F.items():
            if j0 < 15:
                assert s.expand(v0) == 0
    return [s.factor(v[15]) for v in vals]


# Exact sign at each real root, using coprimeness on its rational interval.
def sign_at(F, a0, b0):
    num, den = s.cancel(F).as_numer_denom()
    result = 1
    for z0 in [num, den]:
        h0 = s.Poly(z0, t)
        assert h0.count_roots(a0, b0) == 0
        result *= s.sign(h0.eval(a0))
    assert result in (-1, 1)
    return result


def main():
    gamma = V - s.Rational(10, 11) * Y * N
    assert all(s.cancel(g0) == 0 for g0 in s.Matrix(G) - Par * a * b - Nuc * gamma)
    assert all(s.cancel(z0) == 0 for z0 in (D3 + 11 * U3))
    for p0 in [1, -1]:
        fix = {p: p0}
        h0 = s.Poly(58996 - 309141 * t + 455868 * t**2 - 65772 * t**3 - 93312 * t**4, t)
        assert h0.eval(s.Rational(7, 6)) != 0
        Int = h0.intervals(eps=s.Rational(1, 2**60))
        assert len(Int) == 2
        for vec in (Par.cross(Nuc), Par.cross(U3), Par.cross(D3)):
            vv = [s.cancel(a0.subs(fix)) for a0 in vec]
            assert all(not x0.as_numer_denom()[1].has(t) for x0 in vv)
            assert not s.gcd_list(vv).has(t)
        for vec in (Nuc.cross(U3), Nuc.cross(D3)):
            vv = [s.cancel(a0.subs(fix)).as_numer_denom()[0] for a0 in vec]
            assert not s.gcd_list([*vv, h0.as_expr()]).has(t)
        rr = s.cancel(Par.cross(Nuc).dot(U3).subs(fix) / h0.as_expr())
        assert rr != 0 and not rr.has(t)
        den = Par.cross(Nuc)[2]
        ab0 = s.cancel((-U3.cross(Nuc)[2] / den).subs(fix))
        gam0 = s.cancel((-Par.cross(U3)[2] / den).subs(fix))
        for mode in [1, 2]:
            row = setup(mode, p0)
            # Each leading quantity is linear in the three terms of this scale.
            for val in row:
                ex = s.Poly(s.cancel(val).as_numer_denom()[0], a, b, N, Y, gam)
                assert set(ex.monoms()) <= {
                    (1, 1, 0, 0, 0),
                    (0, 0, 0, 0, 1),
                    (3, 0, 1, 0, 0) if mode == 1 else (0, 3, 0, 0, 0),
                }
            sc0 = 1 if mode == 1 else -11
            sub = (
                {a: 1, b: ab0, N: 1, gam: gam0}
                if mode == 1
                else {a: sc0 * ab0, b: 1, N: 1, gam: sc0 * gam0}
            )
            h, det, rnum, J, D0, zn, B1 = [s.cancel(q0.subs(sub)) for q0 in row]
            rn = s.cancel(rnum / h)
            u0 = s.cancel(-D0 / h)
            zn = s.cancel(-zn.subs(uu, u0) / (2 * J))
            b10 = s.cancel(B1.subs({z: zn, r: rn, uu: u0}) / det)
            for (lo, hi), mult0 in Int:
                assert mult0 == 1
                for vv in (ab0, gam0, h, det, rnum, J, zn):
                    assert sign_at(vv, lo, hi)
                F = zn * zn - 4 * b10
                assert sign_at(F, lo, hi) == -1
                print("p,scale,root,negative discriminant", p0, mode, float(lo))


if __name__ == "__main__":
    main()
