"""Real unbounded directions of branch II outside the order-four axes."""

import sympy as s
from flint import arb, ctx, fmpq

d, e, p, q, w, t = s.symbols("d e p q w t")
R = {
    2: -3 * d / 4,
    3: -3 * e / 4,
    4: p,
    5: s.Rational(21, 16) * d * e,
    6: q,
    7: w,
    8: t,
}


def expansion(r):
    out = [1]
    for n in range(1, 18):
        out.append(
            s.expand(
                sum(((r + 1) * i - n) * R[i] * out[n - i] for i in R if i <= n) / n
            )
        )
    return out


M = expansion(-s.Rational(1, 3))
L = expansion(-s.Rational(4, 3))
E = [M[13], M[14], M[15], M[17], s.expand(L[9] + d * L[7] + e * L[6])]


m = s.symbols("m")
B = -s.Rational(7, 16) - s.Rational(7, 4) * p + s.Rational(7, 16) * m - q


def transform(z):
    z = s.expand(z.subs({d: 1, w: e * B}))
    if z.subs(e, -e) != z:
        z = s.cancel(z / e)
    assert s.expand(z.subs(e, -e) - z) == 0
    return (
        s.Poly(s.expand(z.subs(e**2, m)), p, q, t, m)
        .clear_denoms(convert=True)[1]
        .primitive()[1]
        .as_expr()
    )


fs = list(map(transform, E[:4]))


D23 = expansion(-s.Rational(7, 3))


def even(v):
    return s.expand(v.subs({e: 0, w: 0}))


def dY(n):
    return even(M[n - 3] / 3 - L[n - 3] / 12 + d * L[n - 5] / 16)


def dC(n):
    return even(L[n - 3] / 3 - D23[n - 3] / 3 + d * D23[n - 5] / 4)


levels = [0, 2, 3, 4]
A = s.Matrix(
    [
        [even(s.diff(E[i], e)), even(s.diff(E[i], w)), ell]
        for i, ell in zip(levels, [dY(13), dY(15), dY(17), dC(9) + d * dC(7)])
    ]
)
even14 = even(E[1])
minor = [s.expand(A[[j for j in range(4) if j != i], :].det()) for i in range(4)]


def sgn(a):
    if a > 0:
        return 1
    if a < 0:
        return -1
    raise ValueError(a)


def fl(x):
    a, b = s.fraction(x)
    return fmpq(int(a), int(b))


def evaluate(expr, z, value):
    y = arb(0)
    for coef in s.Poly(expr, z).all_coeffs():
        y = y * value + fl(coef)
    return y


def ideal_roots(polys, vars, dg, nb):
    G = s.groebner(polys, *vars, order="grevlex", method="f5b", domain=s.QQ)
    assert G.is_zero_dimensional
    R = G.fglm("lex").polys
    v = vars[-1]
    assert len(R) == len(vars)
    for var, f in zip(vars[:-1], R[:-1]):
        assert f.as_expr().coeff(var) == 1 and (f.as_expr() - var).free_symbols <= {v}
    F = s.Poly(R[-1].as_expr(), v)
    assert F.degree() == dg and F.sqf_part().degree() == dg
    real = F.intervals(eps=s.Rational(1, 2**900))
    assert len(real) == nb
    print("shape degree, real", dg, nb)
    for (lo, hi), a in real:
        assert a == 1
        xx = arb(fl((lo + hi) / 2), fl((hi - lo) / 2))
        values = [
            evaluate(var - f.as_expr(), v, xx) for var, f in zip(vars[:-1], R[:-1])
        ]
        yield (*values, xx)


def mult(*arr):
    z = {0: 1}
    for p0 in arr:
        zz = {}
        for i, j in z.items():
            for k, ell in p0.items():
                if cut(i, k):
                    continue
                zz[i + k] = zz.get(i + k, 0) + j * ell
        z = zz
    return z


def add(*arr):
    z = {}
    for d0 in arr:
        for k, l in d0.items():
            z[k] = z.get(k, 0) + l
    return z


def scale(F, w):
    return {i: j * w for i, j in F.items()}


def expan(F, alpha, n=21):
    out = [1]
    for k in range(1, n + 1):
        out.append(
            sum(
                ((alpha + 1) * i - k) * F[i] * out[k - i]
                for i in F
                if i and i <= k and not cut(i, k - i)
            )
            / k
        )
    return out


def residue(F, R):
    return sum(
        v * e1
        for v, e1 in zip(
            [F.get(i + 7, 0) for i in range(10)],
            expan({8 - i: j for i, j in R.items()}, -arb(1), 9),
            strict=True,
        )
    )


def get(Aargs, y=0):
    global linear
    linear = bool(y)
    d, e, P, Q, W, T = Aargs
    u = -3 * d / 4
    v = (y - 3 * e) / 4
    w = u * v + 3 * d * e / 4
    h = w - u * e - v * d + 2 * d * e
    U = u - 2 * d
    D = v - 2 * e
    psi = {4: 1, 2: u - d, 1: v - e}
    R = {8: 1, 6: u, 5: v, 4: P, 3: w, 2: Q, 1: W, 0: T}
    F = {8 - i: j for i, j in R.items()}
    alpha = arb(1) / 3
    b1 = expan({3: y}, alpha)
    b2 = expan(F, -alpha)
    M = {
        12 - i: sum(b1[k] * b2[i - k] for k in range(i + 1) if not cut(k, i - k))
        for i in range(22)
    }
    MK = {j: k for j, k in M.items() if j < 0}
    c = M[8] - P - d * u
    L = {4: 1, 2: d, 1: e}
    Lw = {**L, 0: c}
    K = add(
        {j: k for j, k in M.items() if 0 <= j <= 6},
        scale({j: k for j, k in mult(R, Lw).items() if j <= 6}, -1),
    )
    i = K[6]
    j = K[5]
    g = i * j
    r = (D * i + U * j) / h
    det = U * j - D * i
    A = {2: i, 1: j}
    J = residue(mult(K, K), R)
    D0 = scale(mult(R, MK), 3)
    sharp = add(
        {j: k for j, k in D0.items() if j in [4, 2, 1]}, scale(psi, -D0[-1] / h)
    )
    Bstar = residue(mult(sharp, K), R)
    z = -Bstar / (2 * J)
    H = add(R, {0: -T}, scale(psi, -r), A)
    vv = scale(add(sharp, scale(L, -z * z)), arb(1) / 2)
    kp = add(K, scale(Lw, 2 * z))
    BC = add(
        mult(vv, L), scale(add(mult(Lw, kp), scale(mult(H, A), -1), {3: 2 * g}), z)
    )
    bp = add(BC, scale(H, -BC[8]))
    B1 = (i * bp[5] - j * bp[6]) / det
    B2 = (U * bp[5] - D * bp[6]) / det
    B3 = bp[3] - e * bp[6] - d * bp[5] + h * B1
    cc = B3 - r * h * B2 + 2 * g * z
    cc3 = B3 + 2 * g * z - z * r * r * h
    disc = z * z - 4 * B1
    G = (r * h) ** 2 * disc - 4 * g * cc
    DD = G**2 - 16 * g * g * cc * cc

    for aa in (h, i, j, g, r, det, J, z, cc):
        assert sgn(aa) != 0
    if sgn(disc) < 0:
        return "no b1 interval"
    if sgn(G) < 0 or sgn(DD) < 0:
        return "no radial interval"

    def ff(v):
        return (4 * g * v * v + 2 * (cc3 + g * z) * v + cc * z) ** 2 - (
            r * h
        ) ** 2 * z**4 * v

    left = sgn(ff((G - DD.sqrt()) / (8 * g * g)))
    right = sgn(ff((G + DD.sqrt()) / (8 * g * g)))
    assert left == right
    return "same radial signs " + str(left)


def cut(i, j):
    return linear and i % 2 and j % 2


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ctx.prec = 1400
    assert (
        s.groebner([z.subs({d: 0, e: 1}) for z in E], p, q, w, t).polys[0].as_expr()
        == 1
    )
    for T, Q, P, Mv in ideal_roots(fs, (t, q, p, m), 22, 12):
        D = arb(sgn(Mv))
        e0 = (Mv * D).sqrt()
        w0 = e0 * (-7 - 28 * P + 7 * Mv - 16 * Q) / 16
        print("nonzero pair", float(Mv), get((D, e0, P, D * Q, w0, T)))
    for P, Q, T in ideal_roots(
        [z.subs(d, 1) for z in [*minor, even14]], (p, q, t), 18, 4
    ):
        L0 = A[[0, 3], :].subs(d, 1)
        a11, a12, a13, a21, a22, a23 = [
            sum(
                fl(v) * P**i * Q**j * T**k
                for (i, j, k), v in s.Poly(entry, p, q, t).terms()
            )
            for entry in L0
        ]
        dd = a11 * a22 - a12 * a21
        assert sgn(dd)
        e0 = (a12 * a23 - a13 * a22) / dd
        w0 = (a13 * a21 - a11 * a23) / dd
        for C in (arb(1), arb(-1)):
            print("even", float(T), sgn(C), get((C, e0, P, C * Q, w0, T), 1))


if __name__ == "__main__":
    main()
