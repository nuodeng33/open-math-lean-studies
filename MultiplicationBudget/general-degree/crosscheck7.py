"""Independent forward-difference checks for the degree-44 weak and marked Jacobians."""

import onediv7 as mk
import weakdiv7 as wk
from weakdiv7 import X, comb, nmod_mat, p, plus, rows, times, vectors


def coeff(f, i):
    return f[i] if i < len(f) else 0


def split(f, H):
    y = f[:]
    q = [0] * (len(f) - 8)
    assert len(H) == 9 and H[8] == 1
    for j in range(len(q) - 1, -1, -1):
        q[j] = y[j + 8] % p
        for i, b in enumerate(H):
            y[j + i] -= b * q[j]
    assert all(c % p == 0 for c in y[7:])
    return q, [c % p for c in y[:7]]


def linear(a, b):
    return comb(*list(zip(a, b, strict=True)))


def vspace(H, L):
    return [times(H, L), H, X(4), X(2), X(1), X(0)]


def example(seed=211):
    z = vectors(seed)[0]
    d, e, u, v, h = z[:5]
    H = [0, z[7], z[6], h, z[5], v, u, 0, 1]
    L = [0, e, d, 0, 1]
    V = vspace(H, L)
    T = V[0]
    assert (h - u * e - v * d + 2 * d * e) % p
    A, B, C, D = [plus(T, linear(z[i : i + 4], V[1:5])) for i in range(8, 24, 4)]
    U = times(A, B)
    V2 = times(C, D)
    delta = (U[20] - V2[20]) % p
    G = comb((pow(delta, -1, p), U), (-pow(delta, -1, p), V2), (1, linear(z[24:30], V)))
    assert G[20] == 1 and all(x == 0 for x in G[21:])
    G = G[:21]
    F = comb((1, U), (z[30], G), (1, linear(z[31:37], V)))
    W = linear(z[37:43], V)
    Y = plus(times(F, G), W)
    alpha, beta, gamma = Y[42], Y[41], (Y[39] - Y[42] * Y[41]) % p
    gh, gq = split(G, H)
    gn, gp = split(gh, H)
    assert gn[1:] == L[1:]
    fh, fd = split(F, H)
    fm, fc = split(fh, H)
    Ftail = comb((1, fm), (-1, times(L, L)))
    assert all(x == 0 for x in comb((1, Ftail), (-Ftail[4], L))[1:])
    gpars = [gn[0], *gp, *gq]
    wpars = z[:8] + [Ftail[4], Ftail[0]] + fc + fd + gpars + z[37:43]
    mbase = [d, alpha, beta, gamma, e] + z[5:8]
    m1 = mbase + z[8:16] + z[30:37] + gpars + z[37:43]
    m2 = (
        mbase
        + z[16:24]
        + [(z[30] + delta) % p]
        + [(a - delta * b) % p for a, b in zip(z[31:37], z[24:30])]
        + gpars
        + z[37:43]
    )
    assert len(wpars) == 45 and len(m1) == len(m2) == 44
    return Y, wpars, m1, m2


def forward(z, marked):
    if marked:
        d, alpha, beta, gamma = z[:4]
        x = z[4:]
        e = x[0]
        u = (alpha - 3 * d) * pow(4, -1, p) % p
        v = (beta - 3 * e) * pow(4, -1, p) % p
        h = ((gamma + 3 * d * e) * pow(4, -1, p) + u * v) % p
        H = [0, x[3], x[2], h, x[1], v, u, 0, 1]
    else:
        d, e, u, v, h = z[:5]
        x = z[5:]
        H = [0, x[2], x[1], h, x[0], v, u, 0, 1]
    L = [0, e, d, 0, 1]
    V = vspace(H, L)
    G = plus(times(H, plus(times(H, plus(L, [x[19]])), x[20:27])), x[27:34])
    if marked:
        F = comb(
            (
                1,
                times(
                    plus(V[0], linear(x[4:8], V[1:5])),
                    plus(V[0], linear(x[8:12], V[1:5])),
                ),
            ),
            (x[12], G),
            (1, linear(x[13:19], V)),
        )
    else:
        F = plus(
            times(
                H,
                plus(times(H, comb((1, times(L, L)), (x[3], L), (x[4], [1]))), x[5:12]),
            ),
            x[12:19],
        )
    return plus(times(F, G), linear(x[34:40], V))


def verify(z, marked):
    from math import comb as choose

    n = 7
    w = [(-1) ** (j + 1) * choose(n, j) * pow(j, -1, p) % p for j in range(1, n + 1)]
    w = [-sum(w), *w]
    derivatives = []
    for i in range(len(z) - 40, len(z)):
        Y = linear(
            w,
            [
                forward([a + int(i == j) * k for j, a in enumerate(z)], marked)
                for k in range(n + 1)
            ],
        )
        derivatives.extend(Y[r] for r in rows)
    J = nmod_mat(40, 40, derivatives, p)
    assert J == (mk if marked else wk).jac(z)
    return int(J.det())


def main():
    Y, w, a, b = example()
    for case, z, marked in [
        ("weak", w, False),
        ("first", a, True),
        ("second", b, True),
    ]:
        assert forward(z, marked) == Y
        d = verify(z, marked)
        assert d
        print(case, "determinant", d)
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
