"""Exact checks for FOUR-CUTS.md. Use python -B four_cuts.py."""

import sympy as sp
from flint import fmpq
from radial_six import upstream

if not __debug__:
    raise RuntimeError("Assertions required.")


def identities(idx):
    H, p, t = sp.symbols("H p t")
    K, ell = idx.names[0], idx.names[3]
    S = idx.names[7:22]
    R = {i: idx.names[i + 19] for i in range(3, 16)}
    U = S[4]
    shape = {
        idx.names[6]: (S[14] - p) / 4,
        idx.names[5]: (S[13] - H / p) / 4,
        ell: K * t,
    }
    sub = {S[11]: 3 * (S[14] * S[13] - H) / 4}

    def at(f):
        return sp.expand(idx.gg.symbols(f).subs(shape).subs(sub))

    B, M, A = at(idx.Ber), at(idx.Mer), 2 * at(idx.Aer)
    assert all(not q.diff(U) for q in (B, M, A))
    assert sp.expand(M.diff(S[3])) == 1
    assert A.diff(R[11]) == 1
    assert A.diff(R[14]) == -H / (4 * p) - 3 * S[13] / 4
    assert not any(q.diff(R[7]) for q in (B, M, A))
    B6 = sp.Poly(sp.expand(p**3 * B), p)
    M8 = sp.Poly(sp.expand(p**3 * M), p)
    assert (B6.degree(), B6.LC(), B6.TC()) == (6, -S[13] / 64, H**3 / 16)
    assert (M8.degree(), M8.LC()) == (8, -S[13] / 2048)
    N = sp.Poly(sp.expand(p**4 * (A * B + R[15] * M)), p)
    assert (N.degree(), N.LC(), N.TC()) == (
        9,
        -R[15] * S[13] / 2048,
        -(H**4) * R[14] / 64,
    )
    P = H * S[14] - S[13] * p**2
    C, F = [sp.Poly(sp.expand(at(q) / K**3), t) for q in idx.gg.eqs[2:4]]
    c, d, e = C.all_coeffs()
    w, v, g, f = F.all_coeffs()
    assert not sp.expand(c - 2 * p * B.diff(p))
    assert not sp.expand(
        d
        + 4 * p * (M.diff(p) - A.diff(p) / K)
        + p * (3 * S[14] + p) * (B + R[15] / K) / 4
    )
    assert w == 2 * H and not any(q.diff(U) for q in (c, d, w, v, g))
    assert not sp.expand(e.diff(U) - P / (4 * p))
    assert not sp.expand(f.diff(U) - (H * S[14] - 2 * H * p + S[13] * p**2) / (4 * p))
    for q in (C, F):
        assert not sp.expand(q.diff((t, 1)).as_expr().diff(R[7]))
    assert not e.diff(R[7]) and f.diff(R[7]) == 1 / K
    print("Laurent endpoints, S4 slopes and R7 pivot checked.")

    s = sp.Symbol("s")
    move = {
        S[8]: S[8] + s,
        S[6]: S[6] + s * S[14] / 2,
        S[5]: S[5] + s * S[13] / 2,
        S[3]: S[3] + s * (S[14] * S[13] - H) / 8,
    }
    for row in (B, A, M, c, d, v):
        assert not sp.expand(row.subs(move) - row)
    assert not sp.expand(g.subs(move) - g - s * H)
    assert sp.Poly(f.subs(move), s).degree() <= 1
    slope = (S[14] ** 2 - p**2) / 16 + H * (H**2 - S[13] ** 2 * p**2) / (4 * p**2 * P)
    assert not sp.cancel(e.subs(move) - e + s * P * slope / (4 * p))
    print("S8 shift and all slope coefficients checked.")


def cubic():
    c, r, t, b, L, x, z = sp.symbols("c r t b L x z")
    w, v, g, h, j = sp.symbols("w v g h j")
    u = b - c * x / r
    quadratic = c * (z - L) ** 2 + r * (u - b)
    f = w * z**3 + v * z**2 + g * z + h + j * u
    T = sp.expand(f.subs({z: L + t, x: t**2}))
    assert T.coeff(t, 3) == w
    assert sp.expand(T.coeff(t, 1) - (3 * w * L**2 + 2 * v * L + g)) == 0
    for s in (-1, 1):
        assert sp.expand(quadratic.subs({z: L + s * t, x: t**2})) == 0
        assert sp.expand(f.subs({z: L + s * t, x: t**2}) - T.subs(t, s * t)) == 0
    # The sign of this product is the sign of the old cut test.
    assert (
        sp.expand(
            T * T.subs(t, -t) - sp.resultant(quadratic, f, z).subs(x, t**2) / c**3
        )
        == 0
    )
    print("The cubic and both endpoint values checked.")


def degree_test(idx):
    """One exact specialization of the degree-27 polynomial, reduced mod 65521."""
    p, u = sp.symbols("p u")
    pt = idx.buildpt(idx.gg.data(45))
    arr = idx.setup(pt)
    n = arr[-1]
    mod = 65521

    def at(f):
        return sum(
            (int(c.p) * pow(int(c.q), -1, mod) % mod) * p**i
            for i, c in enumerate(f.coeffs())
        )

    # At each p the old test V is at most cubic in u, modulo N.
    terms = []
    for i in range(4):
        pt[11] = fmpq(i)
        assert idx.setup(pt) == arr
        q = idx.gparts(pt, arr)[2]
        basis = sp.prod((u - j) * pow(i - j, -1, mod) for j in range(4) if j != i)
        terms.append(at(q) * basis)
    v = sp.Poly(sum(terms), p, u, modulus=mod)
    f = sp.Poly(at(n), p, u, modulus=mod)
    assert f.degree(p) == 9
    a = f.resultant(v)
    assert a.degree() == 27 and a.gcd(a.diff()).degree() == 0
    print("One 27-cut norm is squarefree modulo", mod)


def endpoints(idx):
    p = idx.z
    s, I = idx.sg, idx.idx
    check = []
    for seed in (44, 45, 46, 47, 48, 49, 50, 52, 53, 54):
        pt = idx.buildpt(idx.gg.data(seed))
        arr = idx.setup(pt)
        H, tau, _, _, _, B, M, _, N = arr
        h, eps, y = s(H), s(tau), s(pt[33] * tau)
        # B=p^3 B_laurent and M=p^4 M_laurent in idx.setup.
        P = H * pt[21] - pt[20] * p**2
        u2 = eps + y + I(B, M)
        v2 = eps - y * s(pt[21]) + I(B, p * P * B.derivative() * M)
        v2 -= I(P, P.derivative() * N) - eps * I(P, P.derivative() * N * p * B)
        assert u2 % 2 == v2 % 2 == 0
        U, V = u2 // 2, v2 // 2
        for delta in (-1, 1):
            pt[11] = fmpq(delta * 10**38)
            assert idx.setup(pt) == arr
            _, j, k = idx.gc(pt, arr)
            assert j + k == h * (delta * V - U)
        check.append((seed, h, eps, U, V))
    print("Original cut checks at two finite heights (seed,h,eps,U,V):", check)


if __name__ == "__main__":
    old = upstream()
    identities(old)
    cubic()
    degree_test(old)
    endpoints(old)
