"""Finite critical competitors at the two seven-product walls, modulo 1009."""

from collision_walls import escape_numerator
from inverse_jet import (
    P,
    X,
    at,
    data,
    det,
    diff,
    dot,
    gcd,
    interp,
    inv,
    inverse,
    jets,
    ker,
    lin,
    mul,
    newpoint,
    plus,
    rank,
    reduce_rows,
    scale,
    transpose,
    trim,
)

if not __debug__:
    raise RuntimeError("enable assertions")


def jac(z):
    return transpose([jets(z, X(i))[0] for i in range(43)])


def vertical(escape):
    z = newpoint(43)
    z[23] = 0
    lam = 2 * z[22] % P if escape else 1
    numerator = escape_numerator if escape else data
    Y, _, H, T, V, F, G, _ = numerator(z)

    def column(i):
        vals = [numerator(plus(z, scale(j, X(i))))[0] for j in range(12)]
        d = lin(interp(11)[1], vals)
        if escape and i == 22:
            d = diff(d, scale(2 * inv(lam), Y))
        return scale(inv(lam), d[:-2])

    J = transpose([column(i) for i in range(43)])
    assert det(J) == (869 if escape else 435)
    R = inverse(J)
    k = R[23]
    W = (
        [X(i) for i in range(7)]
        + [mul(H, X(i)) for i in range(7)]
        + [mul(H, H), mul(H, T), mul(T, T)]
    )
    L = ker([[dot(k, mul(v, d)) for d in W] for v in V])

    def B(d):
        return [[dot(r, mul(v, d)) for v in V] for r in R[:8]]

    assert len(L) == 11
    for d in [X(0), F, G]:
        assert rank(B(d)) == 0 and not any(dot(k, mul(v, d)) for v in V)
    A = [B(lin(l, W)) for l in L]
    _, inds = reduce_rows([[a[i][j] for a in A] for i in range(8) for j in range(6)])
    C = [A[i] for i in inds]
    assert len(C) == 8

    def minors(M):
        return [
            (M[i][j] * M[p][q] - M[i][q] * M[p][j]) % P
            for i in range(8)
            for j in range(6)
            for p in range(i)
            for q in range(j)
        ]

    quadratics = [minors(c) for c in C]
    for i in range(len(C)):
        for j in range(i):
            S = [plus(r, s) for r, s in zip(C[i], C[j], strict=True)]
            quadratics.append(diff(minors(S), plus(quadratics[i], quadratics[j])))
    assert rank(quadratics) == 36
    print("X escape" if escape else "collision", "kernel 11, image 8, quadratics 36")


def inter(w):
    return trim(at(interp(len(w) - 1), w))


def readout():
    z = newpoint(43)
    J = jac(z)
    R = inverse(J)
    L, H = data(z)[1:3]
    D = [X(i) for i in (2, 1, 6, 5, 4, 3, 2, 1)]
    U = [at(R, w)[:8] for w in [[], []] + D[2:]]
    W = [at(R, mul(H if i < 2 else L, D[i]))[:8] for i in range(8)]

    def jacdet(s, t):
        return det(
            [
                plus(X(i), scale(s, u), scale(t, w))
                for i, (u, w) in enumerate(zip(U, W, strict=True))
            ]
        )

    def shift(s, t):
        return plus(z, scale(t, X(37)), scale(s, X(38)))

    assert jacdet(2, 3) * det(J) % P == det(jac(shift(2, 3)))
    coeffs = [at(interp(2), [jacdet(s, t) for s in range(3)]) for t in range(6)]
    c, b, a = [inter(v) for v in transpose(coeffs)]
    d = diff(mul(b, b), scale(4, mul(a, c)))
    dd = [(i * t) % P for i, t in enumerate(d)][1:]
    print("readout determinant", a, b, c, "discriminant", d)
    assert (len(c), len(b), len(a)) == (6, 4, 2)
    assert gcd(gcd(a, b), c) == [1] and len(d) == 7 and gcd(d, dd) == [1]
    assert jacdet(222, 0) == 0 and (2 * 222 * a[0] + b[0]) % P
    return shift(222, 0)


def no_octic(z):
    J = jac(z)
    Y = data(z)[0]
    assert z[23] and rank(J) == 42
    (null,) = ker(J)
    (k,) = ker(transpose(J))
    assert k[3]

    def d2(v):
        return jets(z, v)[1]

    n2 = d2(null)

    def dcut(v):
        return dot(k, diff(d2(plus(v, null)), plus(d2(v), n2))) * inv(2) % P

    border = [dcut(X(i)) for i in range(43)]
    assert dot(k, n2) and border[38]
    A = inverse([r if i != 3 else border for i, r in enumerate(J)])

    def solve(P0):
        return at(A, [v if j != 3 else 0 for j, v in enumerate(P0)])

    print("cubic normal", k[3], "fold", dot(k, n2), "readout", border[38])
    a = 7 * inv(3) % P
    b = (-Y[41] * inv(3) + k[6] * inv(k[3])) % P
    c = (-Y[42] * inv(3) + k[5] * inv(k[3])) % P
    d = (Y[39] * inv(4) - Y[42] * Y[41] * inv(6) + k[8] * inv(k[3])) % P
    print("conic", a, b, c, d, (a * d - b * c) % P)
    assert (a * d - b * c) % P

    def probe(p):
        m = (a * p + c) % P
        x = p * m % P
        y = -(b * p + d) % P
        w = -(k[8] * m + k[6] * x + k[5] * y) * inv(k[3]) % P
        q = lin([m, x, y, w], [X(i) for i in (8, 6, 5, 3)])
        assert not dot(k, q)
        v = solve(q)
        s2 = scale(inv(2), d2(v))
        r = solve(scale(-1, s2))
        vals = [data(plus(z, scale(i, v), scale(i * i, r)))[0][:-2] for i in range(19)]
        s3 = lin(interp(18)[3], vals)
        return dot(k, s2), dot(k, s3)

    f, g = [inter(vals) for vals in transpose([probe(i) for i in range(7)])]
    print("octics", f, g, "gcd", gcd(f, g))
    assert len(f) == 5 and len(g) == 7 and gcd(f, g) == [1]


if __name__ == "__main__":
    vertical(False)
    vertical(True)
    no_octic(readout())
    print("PASS")
