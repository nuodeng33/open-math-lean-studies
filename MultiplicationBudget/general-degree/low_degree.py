"""Universal directions at the low-slot lifting degree."""

from log_index import C, X, add, arb, isolate, m, mul, power, powers, sc, sp

if not __debug__:
    raise RuntimeError("enable assertions")


def test(a, b, expected):
    z0, z1, z2 = map(powers, range(3))
    p = z0**2 - z0 * C + 3 * C**2 / 8 + 2 * z1
    f = -(z0**3) + z0**2 * C - z0 * C**2 / 8 - C**3 / 8 + 2 * z2
    res = sp.Poly(sp.resultant(p, f, C), m).clear_denoms(convert=True)[1].primitive()[1]
    assert res.count_roots(sp.Rational(a, 1000), sp.Rational(b, 1000)) == 1
    root = isolate(
        lambda v: sum(int(c) * v**i for i, c in enumerate(reversed(res.all_coeffs()))),
        a,
        b,
    )

    def evaluate(g):
        out = arb(0)
        for q in sp.Poly(g, m).all_coeffs():
            out = out * root + arb(int(q.p)) / int(q.q)
        return out

    u0, u1 = sp.Poly(f, C).rem(sp.Poly(p, C)).all_coeffs()
    c = -evaluate(u1) / evaluate(u0)
    d, e = arb(-1), -(-root).sqrt()
    L = add(X(4), sc(d, X(2)), sc(e, X(1)))
    W = add(L, [c])
    Z = power(L, -arb(3) / 4, 8)
    eta = (15 - 4 * root) / 32
    u, v = Z[2], Z[3]
    U, D = u - 2 * d, v - 2 * e
    psi = add(X(4), sc(u - d, X(2)), sc(v - e, X(1)))
    H = add([arb(0)] + Z[:8][::-1], sc(-eta, psi))
    B = add(
        power(W, -arb(1) / 2, 20)[::-1], sc(-1, mul(H, H, add(L, [2 * eta - c / 2])))
    )
    for p0 in [mul(H, L), mul(H, X(2)), mul(H, X(1)), H]:
        B = add(B, sc(-B[len(p0) - 1], p0))
    i, j = B[6], B[5]
    h = 7 * U * D / 11
    delta = U * j - D * i
    q3 = U * j + D * i
    assert abs(delta) > 0
    ws = power(W, arb(1) / 2, 30)
    wh3 = mul(H[::-1], H[::-1], H[::-1], power(W, arb(3) / 2, 15))
    h0 = h * (3 * c / 2 - 2 * eta)
    a2, a3, a5 = [2 * (h0 * ws[24 + r] - ws[25] * wh3[8 + r]) for r in (2, 3, 5)]
    L3 = a5 + (u - d) * a3 + (v - e) * a2
    value = delta * L3 - h * (a2 * j - a3 * i) + q3 * (a2 * D - a3 * U)
    assert expected * value > 0
    print("m times 1000 in", a, b, "positive h, sign", expected)


if __name__ == "__main__":
    test(-7119, -7118, -1)
    test(-2658, -2657, 1)
    test(-290, -289, 1)
    test(-272, -271, 1)
    print("PASS")
