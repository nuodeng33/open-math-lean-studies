"""The collision and X-escape hypersurfaces. Standard-library verification."""

from inverse_jet import (
    P,
    X,
    at,
    det,
    diff,
    dot,
    gcd,
    interp,
    inv,
    inverse,
    lin,
    mul,
    newpoint,
    plus,
    rank,
    scale,
    transpose,
    trim,
)
from inverse_jet import data as standard_data

if not __debug__:
    raise RuntimeError("enable assertions")


def escape_numerator(z):
    L = plus(X(4), lin(z[:2], [X(2), X(1)]))
    H = plus(X(8), lin(z[2:8], [X(i) for i in (6, 5, 4, 3, 2, 1)]))
    T = mul(H, L)
    U = [H, X(4), X(2), X(1)]
    M = plus(T, lin(z[8:12], U))
    A = plus(H, lin(z[12:15], U[1:]))
    N = lin(z[15:19], U)
    e = X(1)
    K = lin(z[19:22], U[:3])
    W = [T, *U, X(0)]
    M2 = plus(M, scale(z[22], A))
    B1 = plus(mul(M, M), scale(-2, mul(e, K)), scale(-z[23], mul(K, K)))
    B2 = diff(mul(M2, M2), mul(N, N))
    lam = 2 * z[22] % P
    F = plus(B1, scale(z[24], diff(B2, B1)), lin(z[25:31], W))
    G = plus(diff(B2, B1), scale(lam, lin(z[31:37], W)))
    assert not any(G[21:])
    G = G[:21]
    Y = plus(mul(F, G), scale(lam, lin(z[37:43], W)))
    return Y, L, H, T, W, F, G, T


def check(escape):
    z = newpoint(43)
    z[23] = 0
    data = escape_numerator if escape else standard_data
    lam = 2 * z[22] % P if escape else 1
    Y, L, H, T, V, F, G, _ = data(z)
    Y = scale(inv(lam), Y)
    G = scale(inv(lam), G)
    print("Input escape" if escape else "Collision")

    def series(v, w=()):
        # With a nonzero second-order direction use twice the polynomial degree.
        n = (11 if escape else 9) * (2 if w else 1)
        vals = [data(plus(z, scale(i, v), scale(i * i, w)))[0] for i in range(n + 1)]
        coefficients = [lin(c, vals)[:-2] for c in interp(n)[:4]]
        if not escape:
            return coefficients
        denom = [lam, 2 * (v + [0] * 43)[22] % P, 2 * (list(w) + [0] * 43)[22] % P]
        res = []
        for i, coefficient in enumerate(coefficients):
            entry = plus(
                coefficient,
                *[scale(-denom[j], res[i - j]) for j in range(1, min(i, 2) + 1)],
            )
            res.append(scale(inv(lam), entry))
        return res

    J = transpose([series(X(i))[1] for i in range(43)])
    print("det J", det(J))
    assert det(J) == (869 if escape else 435)
    R = inverse(J)
    u, v = z[2:4]
    k = R[23]
    print("normal", k[:10])
    assert k[3] == (655 if escape else 806)
    D = [mul(L, X(j)) for j in [4, 2, 1]]
    mT = det([[dot(w, d) for d in D] for w in [k, *R[2:4]]])
    print("fourth-space determinant", mT)
    assert mT == (294 if escape else 371)
    W = (
        [X(i) for i in range(7)]
        + [mul(H, X(i)) for i in range(7)]
        + [mul(H, H), mul(H, T), mul(T, T)]
    )

    def terminal_rank(cols):
        return rank([[dot(r, mul(v, d)) for d in cols] for r in [k, *R[:8]] for v in V])

    print("FG", terminal_rank(W))
    assert terminal_rank([X(0), F, G]) == 0 and terminal_rank(W) == 14
    a = 7 * inv(3) % P
    b = (-Y[41] * inv(3) + k[6] * inv(k[3])) % P
    c = (-Y[42] * inv(3) + k[5] * inv(k[3])) % P
    d = (Y[39] * inv(4) - Y[42] * Y[41] * inv(6) + k[8] * inv(k[3])) % P
    print("conic coeff", a, b, c, d, "ad-bc", (a * d - b * c) % P)
    assert not (a * u * v + b * u + c * v + d) % P and (a * d - b * c) % P

    def pq(p, q=1):
        m = q * (a * p + c * q) % P
        x = p * (a * p + c * q) % P
        y = -q * (b * p + d * q) % P
        w = -(k[8] * m + k[6] * x + k[5] * y) * inv(k[3]) % P
        return lin([m, x, y, w], [X(i) for i in (8, 6, 5, 3)])

    def normal_derivs(direction):
        v1 = at(R, direction)
        assert not v1[23]
        v2 = scale(-1, at(R, series(v1)[2]))
        v3 = scale(-1, at(R, series(v1, v2)[3]))
        return v2[23], v3[23]

    C, D = transpose([normal_derivs(pq(s)) for s in range(7)])
    C, D = trim(at(interp(6), C)), trim(at(interp(6), D))
    print("conic forms", C, D, "gcd", gcd(C, D))
    assert len(C) == 5 and len(D) == 7 and gcd(C, D) == [(-u) % P, 1]
    U = (z[2] - 2 * z[0]) % P
    V1 = (z[3] - 2 * z[1]) % P
    h = (z[5] - z[2] * z[1] - z[3] * z[0] + 2 * z[0] * z[1]) % P

    def decode(w):
        i, j, c, d = w
        return [i, j, (c - z[0] * j) % P, (d - z[1] * j) % P]

    N = decode(z[15:19])
    K = decode(z[19:22] + [0] if escape else z[19:23])
    R0 = decode([1] + z[12:15])

    def Q(w):
        i, j, c, d = w
        return [
            t % P
            for t in (
                i * i,
                2 * i * c,
                2 * i * d,
                2 * j * c - U * j * j,
                2 * j * d - V1 * j * j,
                2 * c * d - h * j * j,
            )
        ]

    def delta(w):
        return (V1 * w[1] - U * w[2]) % P

    def relations(w):
        p, x, y, r, s, t = w
        D = delta(w)
        n = (V1 * r - U * s) % P
        t1 = (y * r - x * s) % P
        return [
            (p * n * n - t1 * D) % P,
            ((2 * p * t - x * y) * D + 2 * h * p * t1) % P,
        ]

    def qpos(t):
        if escape:
            q0 = [0, 0, 8 * K[0] % P, 0, 8 * K[1] % P, 8 * K[2] % P]
            q1 = scale(4, Q(N))
            return plus(
                q0, scale(t * inv(lam), diff(q1, q0)), scale(t * (t - lam), Q(R0))
            )
        return plus(
            scale(4, Q(N)),
            scale(2 * t, diff(diff(Q(plus(N, K)), Q(N)), Q(K))),
            scale(t * t, Q(R0)),
        )

    f, g = [
        trim(at(interp(6), vals))
        for vals in transpose([relations(qpos(i)) for i in range(7)])
    ]
    root = lam if escape else 0
    print("h, p, Delta", h, qpos(root)[0], delta(qpos(root)))
    print("quintics", f, g, "gcd", gcd(f, g))
    assert (h, qpos(root)[0], delta(qpos(root))) == (367, 169, 95)
    if escape:
        assert delta(qpos(0)) == 217 and qpos(0)[2] == 563
    else:
        assert delta(Q(R0))
    assert len(f) == len(g) == 6 and gcd(f, g) == [0, (-root) % P, 1]


if __name__ == "__main__":
    check(False)
    check(True)
    print("PASS")
