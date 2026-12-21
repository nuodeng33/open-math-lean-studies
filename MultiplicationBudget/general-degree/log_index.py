"""Exact sign enclosures on universal Laurent directions, no target sample."""

from fractions import Fraction

from flint import arb, ctx

from log_cone import C, m, powers, sp

if not __debug__:
    raise RuntimeError("enable assertions")
ctx.prec = 384
Z0 = arb(0)


def sign(x):
    if x > 0:
        return 1
    if x < 0:
        return -1
    raise ArithmeticError(f"uncertain sign {x}")


def isolate(p, l, r):
    a, b = Fraction(l, 1000), Fraction(r, 1000)
    p0 = p(a)
    assert p0 * p(b) < 0
    for _ in range(250):
        h = (a + b) / 2
        if p(h) * p0 > 0:
            a = h
        else:
            b = h
    return arb(a.numerator) / a.denominator + arb(
        0, arb((b - a).numerator) / (b - a).denominator
    )


def X(k):
    return [Z0] * k + [arb(1)]


def add(*q):
    p = [Z0] * max(map(len, q))
    for t in q:
        for i, a in enumerate(t):
            p[i] += a
    return p


def sc(a, p):
    return [a * x for x in p]


def mul(*q):
    p = [arb(1)]
    for t in q:
        b = [Z0] * (len(p) + len(t) - 1)
        for i, a in enumerate(t):
            for j, x in enumerate(p):
                b[i + j] += a * x
        p = b
    return p


def power(p, r, n):
    b = p[::-1]
    assert b[0] == 1
    out = [arb(1)]
    for j in range(1, n + 1):
        out.append(
            sum(
                b[i] * out[j - i] * ((1 + r) * i - j)
                for i in range(1, min(len(b), j + 1))
            )
            / j
        )
    return out


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def roots(b, c):
    # x^2+b*x+c
    if sign(b * b - 4 * c) < 0:
        return []
    q = arb.sqrt(b * b - 4 * c)
    return [(-b + q) / 2, (-b - q) / 2]


def pencil(d, e, c):
    Y = X(44)
    L = add(X(4), sc(d, X(2)), sc(e, X(1)))
    W = add(L, [c])
    Z = mul(power(Y, arb(1) / 4, 17), power(L, -arb(3) / 4, 17))
    u, v, w = Z[2], Z[3], Z[5]
    h = w - u * e - v * d + 2 * d * e
    U, D = u - 2 * d, v - 2 * e
    eta = Z[9] / h
    psi = add(X(4), sc(u - d, X(2)), sc(v - e, X(1)))
    H = add([Z0] + Z[0:8][::-1], sc(-eta, psi))
    S = mul(power(Y, arb(1) / 2, 25), power(W, -arb(1) / 2, 25))
    G = add(S[:21][::-1], sc(-S[21] / h, psi))
    n = 2 * eta - c / 2
    B = add(G, sc(-1, mul(H, H, add(L, [n]))))
    t = B[12]
    B = add(B, sc(-t, mul(H, L)))
    x, y = B[10], B[9]
    B = add(B, sc(-x, mul(H, X(2))), sc(-y, mul(H, X(1))))
    B = add(B, sc(-B[8], H))
    u1, v1 = B[6], B[5]
    q = D * u1 + U * v1
    C = add(
        mul(add(L, [n]), B),
        sc(-t / 2, mul(L, add(sc(x, X(2)), sc(y, X(1))))),
        sc(-t * t / 4, mul(L, L)),
    )
    C = add(C, sc(-u1, mul(H, X(2))), sc(-v1, mul(H, X(1))))
    C = add(C, sc(-C[8], H))
    C1, C2 = C[6], C[5]
    C3 = C[3] - e * C1 - d * C2
    a2 = -det([u1, v1], [U, D]) / 4
    a1 = det([u1, v1], [x, y]) / 2
    a0 = det([u1, v1], [C1, C2])
    return check(a2, a1, a0, C1, x, U, u1, q, x * v1 + y * u1, 2 * u1 * v1, C3, h)


def check(a2, a1, a0, B, x, U, z, q, e, n, F, h):
    sign(z)
    sign(a2)
    sign(a0)
    ans = 0
    out = []
    for a in roots(a1 / a2, a0 / a2):
        theta = -(B + a * x / 2 - a * a * U / 4) / z
        disc = sign(theta * theta - 4 * a)
        k = [
            sign(F + r * q + e / r + n / (r * r) - a * a * h / 4)
            for r in roots(-theta, a)
        ]
        out.append((sign(2 * a2 * a + a1), disc, k))
        if k:
            ans += sign(2 * a2 * a + a1) * (k[0] - k[1]) // 2
    print("sgn derivative, discriminant, K pair", out, "index", ans)
    return ans


def enum_quartic():
    r0, r1, r2 = map(powers, range(3))
    e1 = r0**2 - r0 * C + 3 * C**2 / 8 + 2 * r1
    e2 = -(r0**3) + r0**2 * C - r0 * C**2 / 8 - C**3 / 8 + 2 * r2
    poly = (
        sp.Poly(sp.resultant(e1, e2, C), m).clear_denoms(convert=True)[1].primitive()[1]
    )
    coeff = list(map(int, poly.all_coeffs()))

    def evalp(t):
        f = 0
        for a in coeff:
            f = f * t + a
        return f

    rem = sp.Poly(e2, C).rem(sp.Poly(e1, C))
    p, q = rem.all_coeffs()

    def rat(expr, t):
        f = arb(0)
        for a in sp.Poly(expr, m).all_coeffs():
            f = f * t + arb(int(a.p)) / int(a.q)
        return f

    intervals = [(-7119, -7118), (-2658, -2657), (-290, -289), (-272, -271)]
    for (l, r), target in zip(intervals, [0, 1, 0, 1], strict=True):
        assert poly.count_roots(sp.Rational(l, 1000), sp.Rational(r, 1000)) == 1
        x = isolate(evalp, l, r)
        c = -rat(q, x) / rat(p, x)
        for sigma in (1, -1):
            print("m*1000 in", l, r, "h sign", sigma)
            assert pencil(arb(-1), -sigma * (-x).sqrt(), c) == target


def enum_axis():
    r = isolate(lambda v: 8 * v**3 - 8 * v**2 + v + 1, -269, -268)
    T = (24 * r**2 - 8 * r + 3) / 8
    V = (16 * r**3 - 8 * r**2 + 6 * r - 5) / 16
    B = (192 * r**4 - 128 * r**3 + 144 * r**2 - 240 * r + 101) / 256
    F = (1536 * r**4 - 1024 * r**3 + 704 * r**2 - 576 * r + 220) / 256
    t = -2 * r
    v = (3 - 8 * r**2) / 8
    b = (-8 * r**3 + 9 * r - 4) / 8
    assert (
        check(
            -v / 4,
            (v * T - V * t) / 2,
            v * B - V * b,
            B,
            T,
            1,
            V,
            2 * V,
            2 * T * V,
            2 * V**2,
            F,
            0,
        )
        == 0
    )


if __name__ == "__main__":
    enum_quartic()
    print("h zero")
    enum_axis()
    print("PASS")
