"""Generic 216 cuts at h=b=0: symbolic reduction, one rational Jacobian and a separating specialization."""

import sympy as sp
from b_growth import A, B, chi, d, e, gs, k, names, one, s, sub, u, v, zero
from b_growth import l as ell
from b_hzero import RAT, Ca, Cq, Ga, Ja, Pa, Qa, a, b, cut, g0, m, p, q, x, y


def H0(obj):
    return sub(
        sub(obj, chi=zero, s=zero, e=zero),
        T9=gs[names.index("T9")] - 2 * sub(b, chi=zero),
    )


pols = [H0((RAT[j] - (u - 2 * A * k, A, zero)[j] * Cq) // a) for j in range(3)] + [
    H0(cut(Ga.derivative(i))) for i in range(4)
]
ys = [x, y]

from flint import nmod_mat, nmod_poly

pn = 65521
Y23 = 24754
seeds = [286, 2093, 2200, 2879, 58493, 65087]
print("identities")
X1, U = sp.symbols("x U")
us = sp.symbols("u")
aa = sp.symbols("T29")


def freduce(f):
    return int(f.p) * pow(int(f.q), -1, pn) % pn


def poly1(f):
    pp = sp.Poly(f, X1)
    return nmod_poly([int(z) for z in pp.all_coeffs()[::-1]], pn)


def evalflag(p0, y17=2, y18=3):
    q0 = pow(p0, -1, pn)
    vals = {n: zero for n in names if n not in ("u", "v", "d", "T29")}
    vals.update(
        A=one * (p0 + 1) / 4,
        B=one * (q0 + 1) / 4,
        k=one * (1 - 3 * p0) / 8,
        l=one * (1 - 3 * q0) / 8,
        T9=one * Y23,
        T14=one * y18,
        T15=one * y17,
    )
    assert freduce(sub(b, **vals).to_dict().get((0,) * len(gs), 0)) == 0
    v0 = -sub(x - v, **vals)
    d0 = -sub(y - d, **vals)
    c = sub(g0, **vals) / 6
    assert c and freduce(next(iter(c.to_dict().values()))) != 0
    # Substitute X=x, Y=c/x after exact expansion
    vals.update(v=v0 + v, d=d0 + d)

    def fl(f):
        pp = sub(f, **vals)
        out = 0
        for powers, coef in pp.to_dict().items():
            assert all(powers[k0] == 0 for k0 in range(3, len(gs) - 1))
            j, k, t = powers[:3]
            fac = coef * next(iter(c.to_dict().values())) ** t
            out += freduce(fac) * us**j * X1 ** (k - t) * aa ** powers[-1]
        return sp.expand(out)

    M0, M1, M2, Gu, Gx, Gy, _Gw = [fl(pp) for pp in pols]
    C = freduce(next(iter(c.to_dict().values())))

    def norm(f):
        return sp.Poly(f, aa, us, X1, modulus=pn).as_expr()

    l0 = norm(X1 * M0)
    l1 = norm(
        (
            2 * p0 * q0 * X1**2 * (X1 * M1 - C * M2 / X1)
            - (q0 * X1**3 - p0 * C * X1) * M0
        ).expand()
    )
    P0 = l1.coeff(aa)
    Q0 = l1.subs({us: 0, aa: 0})
    assert norm(l1 - P0 * (aa + 3 * us) - Q0) == 0
    assert sp.degree(P0, X1) == 4
    P = poly1(P0)
    assert P.gcd(poly1(Q0)) == 1 and P[0] != 0

    def put(expr, z0):
        pp = sp.Poly(expr, aa, us, X1, modulus=pn)
        f0 = sum(
            int(cc) * (-3 * U - Q0) ** i * U**j * X1**k * P0 ** (z0 - i - j)
            for (i, j, k), cc in pp.terms()
        )
        return sp.Poly(f0, U, X1, modulus=pn).as_expr()

    a0 = put(l0, 2)
    f0 = put(sp.expand((X1 * Gx - C * Gy / X1) * X1**3), 3)
    hh = put(sp.expand(Gu * X1), 3)
    if p0 == seeds[0]:
        print("degrees", [(sp.degree(t0, U), sp.degree(t0, X1)) for t0 in (a0, f0, hh)])
    return a0, f0, hh, P, poly1(Q0)


def arr(ff, k):
    return [poly1(ff.coeff(U, i)) for i in range(k + 1)]


def perform(p0):
    c0, f0, h0, P, Q0 = evalflag(p0)
    A0, A1, A2 = arr(c0, 2)
    x0 = nmod_poly([0, 1], pn)
    assert A2 == 3 * x0 and A1 % x0 == 0 and A0 % x0 == 0
    A, B = [(vv // x0) * pow(3, -1, pn) for vv in (A0, A1)]
    assert (3 * B - 2 * Q0) % P == 0 and (3 * A - 2 * Q0**2) % P == 0

    def red(r0):
        t, u, v, w = arr(r0, 3)
        return (t - v * A + w * A * B, u - v * B + w * (B**2 - A))

    F, G = red(f0)
    R = F**2 - B * F * G + A * G**2
    assert R.degree() == 36 and R.gcd(R.derivative()) == 1

    def inv(v):
        g, u, _r = v.xgcd(R)
        assert g == 1
        return u % R

    U0 = (-F * inv(G)) % R
    assert (U0**2 + B * U0 + A) % R == 0
    assert (3 * U0 + Q0).gcd(R) == 1
    G0, G1 = red(h0)
    V = (G0 + G1 * U0) * inv(x0 * P**3) % R
    print(p0, R.degree())
    return R, V


def alltests():
    pairs = [perform(i) for i in seeds]
    mats = [nmod_poly([1], pn)] * 6
    rows = []
    for j in range(216):
        rows.append([int(M[k]) for M in mats for k in range(36)])
        mats = [m * V % R for m, (R, V) in zip(mats, pairs)]
    mat = nmod_mat(rows, pn)
    print("sep", mat.det())
    assert int(mat.det()) == 49716


def forms():
    # Shift to x,y coordinates by bounded translations
    def pol0(g):
        return sub(g, v=2 * v - H0(x), d=2 * d - H0(y))

    L0, L1, L2, gu, gx, gy, gw = map(pol0, pols)
    assert gw == H0(g0) - 6 * v * d
    K = v * L1 - d * L2
    lin = 2 * p * q * K - (q * v - p * d) * L0
    assert lin.derivative(0) == 3 * lin.derivative(len(gs) - 1)
    assert K.derivative(0).derivative(0) == 15 * (q * v - p * d)
    assert K.derivative(0).derivative(len(gs) - 1) == 5 * (q * v - p * d)
    assert K.derivative(len(gs) - 1).derivative(len(gs) - 1) == 2 * (q * v - p * d)
    assert K.derivative(len(gs) - 1).derivative(1).derivative(2) == zero
    for obj in (K, L0):
        assert (
            obj.derivative(len(gs) - 1).derivative(len(gs) - 1).derivative(len(gs) - 1)
            == zero
        )
    assert L0.derivative(0).derivative(0) == 30 * p * q
    assert L0.derivative(0).derivative(len(gs) - 1) == 10 * p * q
    assert L0.derivative(len(gs) - 1).derivative(len(gs) - 1) == 4 * p * q
    assert all(not f.derivative(names.index("T16")) for f in pols + [g0, b])
    assert all(not f.derivative(names.index("T17")) for f in (L0, L1, L2, gx, gy))
    assert gu.derivative(names.index("T17")) == -one
    I = v * gx - d * gy
    assert not I.derivative(3) and not gu.derivative(3)
    assert gx.derivative(3) == -6 * d and gy.derivative(3) == -6 * v
    for pol, degree in [(K, 1), (L0, 1), (I, 3), (gu, 1)]:
        print("degree", degree, max(abs(i[1] - i[2]) for i in pol.to_dict()))
        assert max(abs(i[1] - i[2]) for i in pol.to_dict()) == degree
    assert I.derivative(1).derivative(1).derivative(1) == 18 * (B - ell)
    assert I.derivative(2).derivative(2).derivative(2) == 18
    assert not H0(g0).derivative(0)
    print("leading forms OK")


def generic_checks():
    l0, l1, l2, gu, gx, gy, _gw = pols
    aidx = len(gs) - 1
    assert all(
        not i.derivative(names.index(f"T{j}")) for i in (x, y, b) for j in (10, 11, 13)
    )
    assert all(not i.derivative(names.index("T13")) for i in (l0, l1, l2))
    assert (
        l0.derivative(names.index("T11")) == p / 2
        and l0.derivative(names.index("T10")) == q / 2
    )
    assert (
        l1.derivative(names.index("T11")) == one / 2
        and l1.derivative(names.index("T10")) == zero
    )
    assert (
        l2.derivative(names.index("T11")) == zero
        and l2.derivative(names.index("T10")) == one / 2
    )
    assert not l1.derivative(1).derivative(1) and not l2.derivative(2).derivative(2)
    diff = l0 - p * l1 - q * l2
    assert diff.derivative(1).derivative(2) == 12
    assert not diff.derivative(1).derivative(1) and not diff.derivative(2).derivative(2)
    assert (
        gx.derivative(names.index("T15")) == -one
        and gy.derivative(names.index("T14")) == -one
    )
    assert not gx.derivative(names.index("T14")) and not gy.derivative(
        names.index("T15")
    )
    x0, y0 = H0(x), H0(y)
    for f0 in (l0, l1, l2, gu, gx, gy, H0(g0)):
        assert not any(f0.derivative(names.index("T" + str(i))) for i in range(18, 29))
    for obj in (l0, l1, l2):
        assert max(i[0] + i[aidx] for i in obj.to_dict()) <= 2
    for obj in (gu, x0 * gx - y0 * gy):
        assert max(i[0] + i[aidx] for i in obj.to_dict()) <= 3
    assert not any(obj.derivative(3) for obj in (l0, l1, l2, gu))
    assert (
        l1.derivative(aidx).derivative(aidx) == 2 * q
        and l2.derivative(aidx).derivative(aidx) == 2 * p
    )
    # Substitute p=d, q=C/d into b, verifying Laurent range and both extremal terms.
    S0 = sp.symbols
    M, N, K, P = S0("M N K P")
    bh = sp.sympify(str(sub(b, chi=zero)).replace("^", "**"))
    bh = sp.Poly(
        sp.cancel(
            P**3
            * bh.subs(
                {
                    "A": (M + P) / 4,
                    "B": (N + K / P) / 4,
                    "k": (M - 3 * P) / 8,
                    "l": (N - 3 * K / P) / 8,
                }
            )
        ),
        P,
    )
    assert (
        bh.degree() == 6 and bh.nth(0) == 5 * K**3 / 128 and bh.nth(6) == -5 * N / 1024
    )
    print("generic supports, pivots, six flags OK")


from flint import fmpq as Q
from flint import fmpq_mat


def data216():
    L = [(RAT[i] - (u - 2 * A * k, A, zero)[i] * Cq) // a for i in range(3)]
    va = {n: Q(0) for n in names}
    va.update(A=Q(1), B=Q(1), T29=Q(1))

    def fn(p):
        return p(*(va[n] for n in names))

    # p=q=1, chi=h=0, flags k=l=0
    va["T9"] -= 2 * fn(b)
    va["v"] += 1 - fn(x)
    va["d"] += 2 - fn(y)
    K = x * L[1] - y * L[2]
    d1, d2 = fn(L[0]), fn(K)
    # (delta T11+delta T10)/2 = -d1, (delta T11-2 delta T10)/2=-d2
    va["T10"] += 2 * (d2 - d1) / 3
    va["T11"] -= 2 * d1 + va["T10"]
    assert fn(L[0]) == fn(K) == 0
    va["T13"] += fn(cut(Ga.derivative(3)))
    for i, k0 in ((1, 15), (2, 14), (0, 17)):
        va["T" + str(k0)] += fn(cut(Ga.derivative(i)))
    assert fn(b) == 0 and fn(x) == 1 and fn(y) == 2
    # encode d(A,B) by deriv A−3k/2 etc and d h/d(A,B)
    dh = [Q(5, 2), Q(5, 2)]
    nu = -fn(L[2]) / 3
    G = cut(2 * s * e + Ga)
    ph = (
        Pa * s
        + Qa * e
        + Ca * s**2
        + Ja
        - u * gs[-1]
        + e**3 / 3
        - k * s * s * e
        - ell * s**3 / 3
    )
    grad = [cut(ph.derivative(i)) for i in (0, 1, 2, 4, 5, 3)]
    rows = (
        [t + nu * z for t, z in zip(L, [m, 3 * y, 3 * x])]
        + [m + chi * a]
        + [G.derivative(i) for i in (0, 1, 2, 4, 5, 3)]
        + [chi]
    )
    assert all(fn(ff) == 0 for ff in rows)

    def dx(ff):
        def df(idx):
            return fn(ff.derivative(idx))

        return (
            [
                df(8) - Q(3, 2) * df(10) + dh[0] * df(12),
                df(9) - Q(3, 2) * df(11) + dh[1] * df(12),
            ]
            + [df(i) for i in (0, 1, 2, 4, 5, 3)]
            + [df(names.index("T17")), df(len(names) - 1), Q(0)]
        )

    mat = [dx(ff) for ff in rows]
    mat[1][-1] = 6
    mat[2][-1] = 3
    D15 = fmpq_mat(mat).det()
    for i, j in enumerate([grad[0], grad[1], grad[2], grad[5]] + grad + [-G]):
        mat[i][8] = fn(j)
    D31 = fmpq_mat(mat).det()
    # overdetermination at h=b=0
    print("sample", {k: str(v) for k, v in va.items() if v})
    print(
        "D15",
        D15,
        "Deps",
        D31,
        "nu",
        nu,
        "J",
        fmpq_mat([dx(ff)[:2] for ff in (chi, b)]).det(),
    )
    Jflag = fmpq_mat([dx(ff)[:2] for ff in (chi, b)]).det()
    l0, l1, l2, _gu, gx, gy, _gw = pols
    xx, yy = H0(x), H0(y)
    arr = [l0, xx * l1 - yy * l2, xx * gx - yy * gy]

    def row(ff):
        return [
            fn(ff.derivative(0)),
            fn(ff.derivative(1)) - 2 * fn(ff.derivative(2)),
            fn(ff.derivative(len(gs) - 1)),
        ]

    assert D15 == 432 * Jflag * fmpq_mat([row(ff) for ff in arr]).det()
    assert D15 == 17571280 and D31 == Q(-281703419499004672, 243)
    assert nu == Q(80, 9)


if __name__ == "__main__":
    generic_checks()
    forms()
    data216()
    alltests()
