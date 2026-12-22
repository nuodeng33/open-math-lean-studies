"""Independent exact divisor identities and ordinary long division to weight five."""

from sympy import cancel, expand, symbols
from sympy.polys.domains import QQ
from sympy.polys.rings import ring

if not __debug__:
    raise RuntimeError("enable assertions")


def basic():
    x, u, v, w, d, e, j, t, a, b, c, f, g, i = symbols("x u v w d e j t a b c f g i")
    H = x**8 + u * x**6 + v * x**5 + a * x**4 + w * x**3 + b * x**2 + c * x
    L = x**4 + d * x**2 + e * x
    D = expand(H * (L + j) + f * x**4 + g * x**2 + i * x + t)
    h = w - u * e - v * d + 2 * d * e
    expected = [
        t,
        j * c + i,
        e * c + j * b + g,
        d * c + e * b + j * w,
        d * b + e * w + j * a + f,
        c + d * w + e * a + j * v,
        b + d * a + v * e + j * u,
        w + u * e + v * d,
        a + u * d + j,
        v + e,
        u + d,
        0,
        1,
    ]
    assert all(expand(D.coeff(x, k) - y) == 0 for k, y in enumerate(expected))
    r8 = D.coeff(x, 8) - u * d
    r6 = D.coeff(x, 6) - v * e
    r5 = D.coeff(x, 5) - d * w
    ar = cancel((d * r5 + e * r6 + r8 * (w - d * v - e * u) - D.coeff(x, 3)) / h)
    jr = r8 - ar
    br = r6 - d * ar - jr * u
    cr = r5 - e * ar - jr * v
    assert all(expand(z) == 0 for z in [ar - a, jr - j, br - b, cr - c])
    print("OK: all divisor rows, corrected inverse, both degrees")


def leading(k):
    R = ring("u v w d e a b T", QQ)[0]
    u, v, w, d, e, a, b, T = R.gens
    # Entries are polynomials in r (weight marker), modulo r^6.
    z = R.zero

    def C(*q):
        return list(q) + [z] * (6 - len(q))

    def prod(f, g):
        return [sum((f[j] * g[i - j] for j in range(i + 1)), z) for i in range(6)]

    def plus(f, g):
        return [u + v for u, v in zip(f, g)]

    def minus(f, g):
        return [u - v for u, v in zip(f, g)]

    n = 12 * k + 8
    # Normalized monic blocks H, L+1, D, target coefficients.
    H = {
        8: C(R.one),
        6: C(z, z, u),
        5: C(z, z, z, v),
        4: C(z, z, z, z, a),
        3: C(z, z, z, z, z, w),
    }
    S = {4: C(R.one), 2: C(z, z, d), 1: C(z, z, z, e), 0: C(R.one)}
    D = {0: C(T)}
    for i, y in H.items():
        for j, x in S.items():
            D[i + j] = plus(D.get(i + j, C()), prod(x, y))
    # All terms of f have weight >=8. The fourth drop of N is arbitrary.
    A = (k + 1) * u + k * d
    B = (k + 1) * v + k * e
    C5 = (k + 1) * (w - u * v) - k * d * e
    N = {
        n: C(R.one),
        n - 2: C(z, z, A),
        n - 3: C(z, z, z, B),
        n - 4: C(z, z, z, z, b),
        n - 5: C(z, z, z, z, z, C5 + A * B),
    }
    for i in range(n, 11, -1):
        q = N.get(i, C())
        for j, tj in D.items():
            l = i - 12 + j
            N[l] = minus(N.get(l, C()), prod(q, tj))
        assert N[i] == C()
    a11 = N[11][:]
    for i in range(11, 7, -1):
        q = N.get(i, C())
        for j, tj in H.items():
            l = i - 8 + j
            N[l] = minus(N.get(l, C()), prod(q, tj))
        assert N[i] == C()
    a7 = N[7]
    p = w - u * v + u * e + v * d - 2 * d * e
    q = (u - 2 * d) * (v - 2 * e)
    h = p + q
    r = lambda i: i * (p + i * q)
    assert p * (k + 1) == C5 + A * e + B * d - (3 * k + 2) * d * e
    assert q * (k + 1) ** 2 == (A - (3 * k + 2) * d) * (B - (3 * k + 2) * e)
    assert h == w - u * e - v * d + 2 * d * e
    ex7 = (
        T * (r(2) + 3 * h * T) if k == 3 else -T * (r(3) + 6 * r(2) * T + 6 * h * T * T)
    )
    ex11 = (
        -(r(3) + 5 * r(2) * T + 3 * h * T * T)
        if k == 3
        else r(4) + 8 * r(3) * T + 15 * r(2) * T * T + 4 * h * T**3
    )
    assert a7 == C(z, z, z, z, z, ex7)
    assert a11 == C(z, z, z, z, z, ex11)
    print("OK: degree", n, "weighted long division in the full symbolic head")


def signs():
    a, t, x = symbols("a t x")
    r = lambda i: i * (1 + (i - 1) * a)
    F = r(3) + 6 * r(2) * t + 6 * t * t
    assert expand(F.subs(t, -QQ(1, 2))) == -QQ(3, 2)
    sol = -(1 + 4 * t + 2 * t**2) / (2 + 4 * t)
    assert cancel(F.subs(a, sol)) == 0
    G = r(4) + 8 * r(3) * t + 15 * r(2) * t**2 + 4 * t**3
    num = 22 * t**4 + 44 * t**3 + 45 * t * t + 16 * t + 2
    assert cancel(G.subs(a, sol) + num / (2 * t + 1)) == 0
    assert (
        expand(
            128 * num.subs(t, x - QQ(1, 4))
            - 2816 * x * x * (x + QQ(1, 2)) ** 2
            - 1888 * x * x
            - 48 * x
            - 27
        )
        == 0
    )
    assert 48**2 < 4 * 1888 * 27
    H = -(r(3) + 5 * r(2) * t + 3 * t * t)
    assert expand(3 * H.subs(t, -r(2) / 3) - 16 * a * a - 14 * a - 7) == 0
    assert 14**2 < 4 * 16 * 7
    print("OK: order of the two quadratic roots and R11 signs")


basic()
leading(3)
leading(4)
signs()
