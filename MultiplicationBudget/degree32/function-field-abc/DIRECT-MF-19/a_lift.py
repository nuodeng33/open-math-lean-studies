"""The A-axis formulas over R[l,U]/(U^4)."""

import sympy as sp
from flint import fmpq_mpoly_ctx

if not __debug__:
    raise RuntimeError("Enable assertions.")


def principal():
    keys = "K u w L g q p s11 s10 s7 s6 s3 s2"
    ring = fmpq_mpoly_ctx.get(tuple(keys.split()))
    K, u, w, ell, g, q, p, s11, s10, s7, s6, s3, s2 = ring.gens()
    a, b = -p / 4, -q / 4
    one, zero = ring.constant(1), ring.constant(0)

    def poly(pairs):
        z = [zero] * 33
        for i, c in pairs.items():
            z[i] = c
        return z

    def mul(x, y):
        z = [zero] * 33
        for i, c in enumerate(x):
            if c:
                for j, t in enumerate(y):
                    if t and (i % 4 + j % 4) < 4:
                        z[i + j] += c * t
        return z

    def div(f, g0):
        n = max(i for i, h in enumerate(g0) if h)
        assert not n % 4 and g0[n] == one
        q0, rr = [zero] * 33, f[:]
        for i in range(32, n - 1, -1):
            t = q0[i - n] = rr[i]
            if t:
                for j, h in enumerate(g0):
                    if h and i % 4 + j % 4 < 4:
                        rr[i - n + j] -= h * t
        assert not any(rr[n:])
        return q0, rr

    def add(*terms):
        return [sum((w * z[i] for w, z in terms), zero) for i in range(33)]

    def exact(v, t):
        z = v // t
        assert z * t == v
        return z

    S = poly({16: one, 11: s11, 10: s10, 7: s7, 6: s6, 3: s3, 2: s2})
    e = poly({4: one, 2: a, 1: b})
    D, _ = div(S, e)
    Z, rr = div(S, mul(e, e))
    B = rr[7]
    T = div(S, mul(mul(e, e), e))[1][11]
    assert T == s11 + 3 * p * q / 4
    L = T * ell - K * B / 2
    for j in (0, 1, 2, 4):
        Z[j] = D[j] = zero
    z = L + b * u + a * w
    F = add((K, D), (-ell, Z), (one, poly({6: u, 5: w, 3: z})))
    J, rem = div(mul(F, F), S)
    assert not rem[15]
    Q = poly(
        {
            4: g,
            2: a * g + K**3 * p / 8 - rem[14] / 2,
            1: b * g + K**3 * q / 8 - rem[13] / 2,
        }
    )
    sh = add((one / 2, J), (one, poly({0: g - K**3 / 8})))
    H = add((K, F), (one, Q))
    rr = add((-2 * K**2, mul(S, sh)), (-K, mul(sh, sh)), (one, mul(H, H)))
    assert not any(rr[13:])
    pi = add((one, rr), (-rr[12], D))
    low = add((one, pi), (-pi[8], Z))
    E0 = exact(rr[11], K**2)
    E1, E2, E3 = [exact(pi[j], K) for j in (10, 9, 7)]
    E3 -= 2 * b * E1 + 2 * a * E2
    m = L - q * u - p * w
    E4 = exact(
        2 * K * w * low[6] - (K * pi[8] + ell * rr[12]) * m - 2 * u * w * rr[12], K
    )
    E5 = 2 * (u * low[5] - w * low[6])
    E6 = 2 * (w * low[3] - z * low[5]) + 2 * q * E4 + (q + b) * E5
    E4 += g * (E3 + p * E2 - q * E1) / 2
    return [E0, E1, E2, E3, E4, E5, E6], sp.symbols(keys)


def check_readout():
    # Changing representatives modulo the free readout changes g as well.
    z, K, x, y, a, b, b4, b2, b1 = sp.symbols("z K x y a b b4 b2 b1")
    e = z**4 + a * z**2 + b * z
    S = z**16 + x * z**14 + y * z**13 + sp.Symbol("s12") * z**12
    F = K * (z**12 + (x - a) * z**10 + (y - b) * z**9) + sp.Symbol("f8") * z**8
    B = b4 * z**4 + b2 * z**2 + b1 * z
    delta = sp.Poly(2 * F * B + B**2 - 2 * K * b4 * S, z)
    assert delta.degree() <= 14
    correction = K * b4 * e + (delta.nth(14) * z**2 + delta.nth(13) * z) / 2
    assert not sp.expand(correction - K * B)
    A, B, F1, F2, u, w, p, q, L, X, Y, Z = sp.symbols("A B F1 F2 u w p q L X Y Z")
    ell = z**4 + A * z**2 + B * z
    for i, j in ((1, 2), (2, 1)):
        U, V = F1 * z**i, F2 * z**j
        ep = sp.Poly(ell + a * V + b * U, z)
        a0, b0 = ep.nth(2), ep.nth(1)
        S0 = sp.Poly(ell**4 + ((p + 4 * a) * V + (q + 4 * b) * U) * ell**3, z)
        p0, q0 = S0.nth(14) - 4 * a0, S0.nth(13) - 4 * b0
        t = sp.Poly(u * V * ell + w * U * ell + (L + b * u + a * w) * U * V, z)
        u0, w0 = t.nth(6), t.nth(5)
        L0 = t.nth(3) - b0 * u0 - a0 * w0
        assert not sp.expand(L0 - F1 * F2 * L)
        assert not sp.expand(q0 * u0 + p0 * w0 - F1 * F2 * (q * u + p * w))
        row = sp.Poly(X * V * ell + Y * U * ell + Z * U * V, z)
        term = row.nth(3) - (q0 + b0) * row.nth(6) - (p0 + a0) * row.nth(5)
        assert not sp.expand(term - F1 * F2 * (Z - (q + b) * X - (p + a) * Y))
    print("Both physical changes of basis and the free readout correction checked.")


def compare(matrix, d, r):
    eq, sym = principal()
    K, u, w, ell, g, q, p, s11, s10, s7, s6, s3, s2 = sym
    k, t, U, G, theta, P, W, D, E, V, v, Q = sp.symbols("k t U G theta P W D E V v Q")
    alpha = sp.Integer(-4)
    ls = {
        K: k / t**2,
        u: k * alpha * U**2 * W / t**2,
        w: U / t**3,
        ell: 1 / t**3,
        g: G / t**6,
        q: r * U,
        p: k * alpha * U**2 * t * P,
    }
    ls[s11] = k * alpha * U**3 * t * (theta - 3 * r * P / 4)
    ls[s10] = 2 * alpha * U**2 * D
    ls[s7] = alpha * U**3 * E
    ls[s6] = 4 * alpha * U**2 * v / (k * t)
    ls[s3] = alpha * U**3 * V / (k * t)
    ls[s2] = 4 * U**2 * Q / (k**2 * t**2)

    def cv(f):
        return sum(
            sp.Rational(str(c))
            * sp.prod(ls[x0] ** int(m) for x0, m in zip(sym, powers))
            for powers, c in f.terms()
        )

    ff = [
        sp.expand(cv(f) * t**a / U**b / (k * alpha if i != 2 else 1))
        for i, (f, a, b) in enumerate(
            zip(eq, [5, 8, 9, 8, 14, 14, 14], [3, 2, 1, 3, 3, 3, 4])
        )
    ]
    g0 = 1 - r / 2 + k**3 * (4 - 3 * r) / 8
    assert not sp.expand(ff.pop(2) - 2 * (G - g0))
    lhs = sp.Matrix(ff).subs(G, g0)
    rhs = matrix.subs(d, k**3) * sp.Matrix([theta, P, W, D, E, V, v, Q, 1])
    assert all(not sp.expand(f) for f in lhs - rhs)
    TT, ZZ, gamma, eta, xi, pa, ma = sp.symbols("T Z gamma eta xi pa ma")
    change = {
        U: -1 / (2 * TT),
        t: -4 * ZZ / (k * TT),
        theta: 3 * (r * P - TT**4 / ZZ) / 4,
        D: -xi * TT**2 / 4,
        E: pa * TT**3,
        V: -4 * ma * TT**2 * ZZ,
        v: eta * TT * ZZ / 2,
        Q: 8 * gamma * ZZ**2,
    }
    for key, val in zip((s11, s10, s7, s6, s3, s2), (3, xi, pa, eta, ma, gamma)):
        assert not sp.cancel(2 * ls[key].subs(change) - val)
    print("Seven-row equations, L, and all five direction scalings checked.")


if __name__ == "__main__":
    from h_zero import d, r
    from quarter_positive import initial
    from radial_six import upstream

    check_readout()
    compare(initial(upstream()), d, r)
