"""Exact generic gcd witness for the mixed 16 by 12 pencil."""

from itertools import pairwise

from flint import nmod_poly as PP

if not __debug__:
    raise RuntimeError("enable assertions")
p = 1009
x = PP([0, 1], p)
q = x**4
S = x * x
i0 = x**0


def inv(a):
    return pow(int(a), -1, p)


def c(f, j):
    return int(f[j])


def res(F, G):
    return c(F % G, G.degree() - 1)


def lin(Z, V):
    return sum(v * z for z, v in zip(Z, V[: len(Z)], strict=True))


def ipoly(L):
    O = PP([], p)
    a = i0
    i = 0
    while L:
        O += a * L[0]
        i += 1
        a = a * (x - i + 1) * inv(i)
        L = [(b - a) % p for a, b in pairwise(L)]
    return O


def brackets(Z):
    n = Z.degree()
    return [c(Z, n - 2), c(Z, n - 3), (c(Z, n - 5) - c(Z, n - 2) * c(Z, n - 3)) % p]


def sample():
    L = q + 3 * S + 2 * x
    M = q + S + 4 * x
    H = x**8 + 2 * x**6 + x**5 + 4 * q + 2 * x**3 + 3 * S + 7 * x
    T = H * L
    P = (T + H + x) * M
    V = [P, T, H, q, S, x, i0]
    a = (P + lin([0, 1, 2, 3, 4, 5], V)) * (T + lin([0, 0, 6, 7, 8, 9], V))
    b = (P + lin([0, 9, 8, 4, 3, 1], V)) * (T + lin([0, 0, 2, 7, 1, 8], V))
    D = (b - a) / 4
    A = a + 3 * D + lin([2, 3, 5, 7, 11, 13, 17], V)
    B = D + lin([3, 2, 4, 1, 5, 35], V)
    W = P + lin([0, 7, 3, 1, 19, 2, 4], V)
    return A, B, W, H, L, M


def invert(A, B, W):
    aa = brackets(A)
    ww = brackets(W)
    bb = brackets(B)
    m = [(2 * w - a) % p for w, a in zip(ww, aa, strict=True)]
    t = [(a - w) % p for a, w in zip(aa, ww, strict=True)]
    f, g = m[:2]
    M = q + f * S + g * x
    assert (m[2] + f * g) % p == 0
    j, k, ell = [(b - 2 * s) % p for b, s in zip(bb, t, strict=True)]
    z1 = 2 * j * k * inv(ell + f * k + g * j + j * k) % p
    d, e = (f - j * inv(z1)) % p, (g - k * inv(z1)) % p
    L = q + d * S + e * x
    K = A // (W * L)
    K -= c(K, 0)

    def psi(u, v):
        return q + (c(K, 6) - u) * S + (c(K, 5) - v) * x

    hL = res(K, L)
    hM = res(K, M)
    theta = c(A - W * K * L, 19)

    def residual(x0):
        z0 = (theta - x0 * hM) * inv(hL) % p
        H = K - x0 * psi(f, g) - z0 * psi(d, e)
        T = H * L

        def terms(R, i, j):
            dR = R - T * T * i - H * W * j
            assert dR.degree() <= 20 and not dR[19]
            F = dR // W
            F -= c(F, 0)
            assert c(F, 3) == 0
            U = (T * H) // W
            U -= c(U, 0)
            assert c(U, 3) == 0
            rr = c(dR - W * F, 15) * inv(c(T * H - W * U, 15)) % p
            F = F - rr * U
            return res(R - W * F, H)

        return H, terms(A - W * T, x0, z0), terms(B, (1 - z1) % p, z1)

    vals = [residual(i) for i in range(7)]
    pa = ipoly([a for _, a, b in vals])
    pb = ipoly([b for _, a, b in vals])
    assert pa.degree() == 4 and pb.degree() == 3 and pa.gcd(pb) == x
    print("quartic", pa, "cubic", pb, "gcd", pa.gcd(pb))
    for i, (hh, a, b) in enumerate(vals):
        if i == 0:
            assert a == b == 0
    return L, M, pa, pb, residual


if __name__ == "__main__":
    A, B, W, H, original_l, m = sample()
    L, M, pa, pb, residual = invert(A, B, W)
    assert L == original_l and M == m and residual(0)[0] == H
    print("PASS")
