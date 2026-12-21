import itertools

import sympy as s
from flint import fmpq_mpoly_ctx

if not __debug__:
    raise RuntimeError("Enable assertions.")


def acheck():
    keys = "j g f W d U s10 s6 s2 r14 r10 r6 b c tau r11 r7 r3"
    syms = s.symbols(keys)
    ctx = fmpq_mpoly_ctx.get(tuple(keys.split()))
    J, G, F, W, D2, U, s10, s6, s2, r14, r10, r6, b, c, tau, r11, r7, r3 = ctx.gens()
    one, zero = ctx.constant(1), ctx.constant(0)

    def vec(dct):
        l = [zero] * 33
        for i, v in dct.items():
            l[i] = v
        return l

    def times(x, y):
        c = vec({})
        for i, u in enumerate(x):
            if u:
                for j, v in enumerate(y):
                    if v and i % 4 + j % 4 < 4:
                        c[i + j] += u * v
        return c

    def linear(*terms):
        return [sum((w * x[i] for w, x in terms), zero) for i in range(33)]

    def quotient(x, y):
        n = max(i for i, v in enumerate(y) if v)
        assert n % 4 == 0 and y[n] == one
        r = x[:]
        q = vec({})
        for i in range(32, n - 1, -1):
            v = q[i - n] = r[i]
            for j in range(n + 1):
                if i % 4 + j % 4 < 4:
                    r[i - n + j] -= v * y[j]
        return q, r

    S = vec({16: one, 11: 3 * one / 2, 10: s10, 7: b, 6: s6, 3: c, 2: s2})
    R = vec({14: r14, 10: r10, 6: r6, 15: tau, 11: r11, 7: r7, 3: r3})
    e = vec({4: one, 1: -F, 2: -D2})
    D = quotient(S, e)[0]
    Z, r2 = quotient(S, times(e, e))
    Bstar = r2[7]
    T = quotient(S, times(e, times(e, e)))[1][11]
    for i in (0, 1, 2, 4):
        D[i] = Z[i] = zero
    L = -J * T - (Bstar + tau) / 2
    h = L - F * U - D2 * W
    m = L - 4 * F * U - 4 * D2 * W
    P = linear((one, D), (J, Z), (one, vec({6: U, 5: W, 3: h})))
    Q, rem = quotient(times(P, P), S)
    assert not (rem[15] + tau)
    X = linear(
        (one, P),
        (G, e),
        (one, vec({2: (D2 - rem[14] - r14) / 2, 1: (F - rem[13]) / 2})),
    )
    phi = linear((one / 2, Q), (one, vec({0: G - one / 8})))
    rr = linear(
        (one, R), (-2, times(S, phi)), (-1, times(phi, phi)), (one, times(X, X))
    )
    assert not any(rr[13:])
    pi = linear((one, rr), (-rr[12], D))
    pp = pi[8] - J * rr[12]
    a6, a5, a3 = [
        pi[i] - Z[i] * pi[8] - rr[12] * u for i, u in ((6, U), (5, W), (3, h))
    ]
    a3 -= 3 * F * a6 + 3 * D2 * a5

    eq = [
        pi[9],
        pi[10],
        rr[11],
        pi[7],
        2 * W * a6 - m * pp,
        U * a5 - W * a6,
        W * a3 - m * a5 - 3 * F * (U * a5 - W * a6),
    ]
    j, g, f, w, d, u, A, B, C, r14, r10, r6, b, c, tau, r11, r7, r3 = syms
    Z = s.symbols("Z")
    M = s.symbols("M")

    def get(poly):
        return sum(
            s.Rational(str(co)) * s.prod(z ** int(i) for z, i in zip(syms, powers))
            for powers, co in poly.terms()
        )

    expr = s.Matrix([get(h0) for h0 in eq]).subs({r14: 0, r6: 0, r10: 0})
    assert (
        s.expand(expr[0] - ((2 * g - 2 * j * j - 1) * w - j * (4 * j * j + 3) * f)) == 0
    )
    F0 = (2 * g - 2 * j * j - 1) * M
    W0 = j * (4 * j * j + 3) * M
    terms = [d, u, M, A, B, C, b, c, tau, r11, r7, r3]
    dd = expr.xreplace({f: F0, w: W0, u: u - A - F0**2 - 2 * j * d})
    assert not s.expand(dd[0])

    x = s.symbols("x")
    rows = []
    basis = [
        j * d,
        u,
        M**2,
        A,
        j * B,
        C,
        s.Rational(3, 2) * j / M,
        b / M,
        j * c / M,
        tau / M,
        j * r11 / M,
        r7 / M,
        j * r3 / M,
    ]
    for i, term in enumerate(dd[1:]):
        h0 = s.expand(term / M ** [0, 1, 1, 1, 1, 2][i])
        if i == 1:
            h0 = s.expand(j * h0)
        # All basis monomials are pairwise distinct, including the inverse of M.
        ls = []
        for b0 in basis:
            powers = b0.as_powers_dict()
            c0 = h0
            for z0 in terms:
                c0 = s.expand(c0).coeff(z0, int(powers[z0]))
            ls.append(
                s.expand(c0 / (b0.as_coeff_Mul()[0] * j ** powers[j])).subs(j**2, x)
            )
        assert not any(t0.has(j) for t0 in ls)
        assert (
            s.expand(h0 - sum(co.subs(x, j * j) * val for co, val in zip(ls, basis)))
            == 0
        )
        rows.append(ls)
    return s.Matrix(rows)


g, x = s.symbols("g x")
p, m, w, u, v, z = s.symbols("p m w u v z")
P = [1, p, m, w, u, v, z]
M = acheck()
q = 4 * g**2 + 4 * g * x - g + 4 * x
el = (M[4, :] + q * M[0, :]).applyfunc(s.factor)
F = s.expand(-2 * el[2])
assert all(el[k] == 0 for k in (0, 1, 6, 7, 8, 9, 10, 11, 12))
assert F.subs(g, -1).expand().coeff(x, 3) == 80
assert s.factor(F.subs(g, -s.Rational(1, 4))) == -((4 * x + 3) ** 3) * (6 * x - 1) / 8
print("F =", F)

R = M[[0, 1, 2, 3, 5], :]
for col in (6, 12):
    # The eliminated row need not be reinserted: it is a multiple of F.
    ideal = [F] + [
        R[ix, [0, 1, 2, col]].det(method="domain-ge")
        for ix in itertools.combinations(range(5), 4)
    ]
    basis = s.groebner(ideal, g, x, order="grevlex", domain=s.QQ)
    assert basis.reduce(x**2 * (4 * x + 3) ** 6)[1] == 0
print("Both endpoint columns have rank four on F=0, x>0.")
# Projection rank for the inhomogeneous labels.
o = 8 * g**2 - 16 * g * x - 8 * g - 4 * x + 1
assert (
    s.expand(
        R[:, [1, 9, 10, 11, 12]].det(method="domain-ge")
        + (4 * x + 3) * (-2 * g + 2 * x + 1) * o / 16
    )
    == 0
)

T = R[:, :3].row_join(R[:, 6:])
for i in range(7):
    T[:, 3 + i] *= x ** (i // 2) * [3, 1, 1, 2, 2, 2, 2][i]
D = {
    (i, j): s.Poly(T[:, [0, 1, 2, 3 + i, 3 + j]].det(method="domain-ge"), x, g)
    for i, j in itertools.combinations(range(7), 2)
}


def lead(infinity):
    y = s.symbols("y")
    # g=0-2*x+O(x^2) resp. -1+5/(4*x)+O(1/x^2)
    g0, g1 = (-1, s.Rational(5, 4)) if infinity else (0, -2)
    fy = s.expand(
        F.subs({x: 1 / y if infinity else y, g: g0 + g1 * y})
        * (y**4 if infinity else 1)
    )
    assert not fy.coeff(y, 0) and not fy.coeff(y, 1)
    B = {}
    for (i, j), poly in D.items():
        sign = -1 if infinity else 1
        n0 = min(sign * k for k, l in poly.monoms())
        a0 = sum(c * g0**l for (k, l), c in poly.terms() if sign * k == n0)
        b0 = sum(c * g0**l for (k, l), c in poly.terms() if sign * k == n0 + 1)
        b0 += sum(
            c * l * g1 * g0 ** (l - 1)
            for (k, l), c in poly.terms()
            if l and sign * k == n0
        )
        assert a0 or b0
        n, co = (n0, a0) if a0 else (n0 + 1, b0)
        for k in range(j - i):
            lab = (i + k, j - 1 - k)
            if lab not in B or n < B[lab][0]:
                B[lab] = (n, co * P[i] * P[j])
            elif n == B[lab][0]:
                B[lab] = (n, co * P[i] * P[j] + B[lab][1])
    val = lambda perm: sum(B[i, j][0] for i, j in enumerate(perm))
    perms = list(itertools.permutations(range(6)))
    low = min(map(val, perms))
    ans = 0
    for perm in perms:
        if val(perm) != low:
            continue
        flips = sum(perm[i] > perm[j] for i, j in itertools.combinations(range(6), 2))
        ans += (-1) ** flips * s.prod(B[i, j][1] for i, j in enumerate(perm))
    print("infinity" if infinity else "zero", low, s.factor(ans))
    if infinity:
        assert low == -70
        assert not s.expand(
            ans + 612709757329767363772416 * p**2 * z * (p * z - m * v) ** 4
        )
    else:
        assert low == 15
        factors = s.factor_list(s.cancel(ans / z))
        assert factors[0] > 0 and all(not n % 2 for poly, n in factors[1])


lead(False)
lead(True)
