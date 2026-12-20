"""Two-scale B limit for the small last coefficients in the quartic chart."""

import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions.")

j, k, t, z = sp.symbols("j k t z")
ep = j * k
L = j**4
h0, alpha, beta0, gamma = sp.symbols("h0 alpha beta0 gamma")
chi = h0 * ep**63
F = [1, ep**29, ep**34, chi]
p, m, K, U = sp.symbols("p m K U")
a, b, c, d, e, q, r, h, be, n, n0, v, v0 = sp.symbols("a b c d e q r h be n n0 v v0")


def mul(A, B):
    out = [sp.Integer(0)] * 7
    for i, u in enumerate(A):
        for l, vv in enumerate(B):
            out[i + l] += u * vv
    for i in (6, 5, 4):
        out[i - 4] += (t - gamma * ep**12) * out[i]
        out[i - 3] -= beta0 * ep**9 * out[i]
        out[i - 2] -= alpha * ep**6 * out[i]
    return out[:4]


def scale(i, l):
    if i == 0:
        return L ** (8 - l)
    if i == 3:
        return chi * L ** max(0, 4 - l)
    return F[i] * L ** max(0, 6 - l)


def lead(f, sc):
    den = sp.Poly(sc, j, k)
    assert len(den.terms()) == 1
    ((a0, b0), div) = den.terms()[0]
    terms = sp.Poly(f, j, k)
    for (a1, b1), coef in terms.terms():
        if coef:
            assert a1 >= a0 and b1 >= b0, (f, sc, a1, b1)
    return (
        sum(
            coef * k ** (b1 - b0)
            for (a1, b1), coef in terms.terms()
            if a1 == a0 and coef
        )
        / div
    )


def order_at_least(f, sc, n):
    """The scaled expression is O(j^n) for 0<k<=1."""
    lead(f, sc * j**n)


def check(f, i, lo, hi, goal, form=scale, zero=None):
    ft = sp.Poly(sp.expand(f), t)
    assert ft.degree() <= hi
    for l in range(lo, hi + 1):
        left = lead(ft.nth(l), form(i, l))
        order_at_least(ft.nth(l) - left * form(i, l), form(i, l), 4)
        if zero:
            left = sp.sympify(left).subs(zero)
        assert sp.expand(left - goal(l)) == 0, (i, l, left, goal(l))


def target():
    # Independently bounded coefficients in the normalized square root.
    def var(i, l):
        return sp.Symbol(f"s{i}_{l}")

    S = [
        t**4 + sum(var(0, l) * ep ** (48 - 12 * l) * t**l for l in range(3)),
        sum(var(1, l) * ep**i * t**l for l, i in enumerate([45, 33, 40])),
        sum(var(2, l) * ep**42 * t**l for l in range(3)),
        chi * (3 * t**2 + (p + ep**12 * var(3, 1)) * t + m + ep**12 * var(3, 0)) / 2,
    ]
    Y = mul(S, S)
    for i in range(3):
        Y[i] += sum(
            sp.Symbol(f"R{i}_{l}") * ep ** (96 - 3 * i - 12 * l) * t**l
            for l in range(4)
        )
    Y[3] += chi * (
        L * K * t**3
        + (L**2 * U + ep**12 * var(3, 2)) * t**2
        + ep**12 * var(3, 3) * t
        + ep**24 * var(3, 4)
    )
    check(Y[0] - t**8, 0, 2, 7, lambda l: 0)
    check(Y[1], 1, 1, 7, lambda l: 2 * var(1, 1) * k**4 if l == 5 else 0)
    check(Y[2], 2, 1, 7, lambda l: 2 * var(2, 0) * k**8 if l == 4 else 0)
    v1 = k**12 * (var(3, 3) + 2 * var(1, 1) * var(2, 0) / h0)
    check(Y[3], 3, 0, 6, lambda l: [0, v1, U, K, m, p, 3][l])
    for l in range(1, 8):
        term = sp.expand(Y[1]).coeff(t, l)
        order_at_least(term.subs(var(1, 1), 0), scale(1, l), 8)
        lead(term - term.subs(var(1, 1), 0), k**4 * scale(1, l))
    order_at_least(Y[3].subs(t, 0), scale(3, 0), 8)


def diagram():
    def var(f, i, l):
        return sp.Symbol(f"{f}{i}_{l}")

    D = [t**2 + d * t + e]
    N = [n * t + n0]
    V = [v * t + v0]
    P = [t**3 + L * a * t**2 + L**2 * b * t + L**3 * c]
    Q = [t**5 + sum(var("Q", 0, l) * L ** (5 - l) * t**l for l in range(5))]
    for i in [1, 2]:
        D.append(F[i] * (var("D", i, 1) * t + var("D", i, 0)))
        N.append(F[i] * var("N", i, 0))
        V.append(F[i] * var("V", i, 0))
        P.append(
            F[i] * sum(var("P", i, l) * L ** max(0, 1 - l) * t**l for l in range(3))
        )
        Q.append(
            F[i] * sum(var("Q", i, l) * L ** max(0, 3 - l) * t**l for l in range(5))
        )
    D.append(chi * h)
    N.append(0)
    V.append(0)
    # P=M+N, N=qD plus the corrections above. Its third-residue slope
    # is fixed by the exact seventh-degree flag identity.
    slope = chi * h + F[1] * F[2] * (
        var("D", 1, 1) * var("P", 2, 2)
        + var("D", 2, 1) * var("P", 1, 2)
        - 2 * var("D", 1, 1) * var("D", 2, 1)
    )
    P.append(slope * t + chi * r)
    Q.append(chi * sum(var("Q", 3, l) * L ** max(0, 1 - l) * t**l for l in range(4)))
    W = [P[i] - 2 * (q * D[i] + N[i]) for i in range(4)]
    prop = [Q[i] - f - V[i] for i, f in enumerate(mul(D, W))]
    prod = [f + L**6 * be * D[i] for i, f in enumerate(mul(P, Q))]

    def co(f, l):
        return sp.Poly(sp.expand(f), t).nth(l)

    def raw(i, l):
        return F[i]

    w0 = t**3 - 2 * (q * D[0] + n * t + n0)
    check(prop[0], 0, 0, 4, lambda l: co(t**5 - D[0] * w0 - V[0], l), raw)
    p0 = t**3 + a * t**2 + b * t + c
    q0 = t**5 + sum(var("Q", 0, l) * t**l for l in range(5))
    check(prod[0] - t**8, 0, 2, 7, lambda l: co(p0 * q0 + be * t**2, l))
    for i in [1, 2]:
        pp = var("P", i, 2)
        P1 = var("P", i, 1) * t + var("P", i, 0)
        Q1 = sum(var("Q", i, l) * t**l for l in range(4))
        w1 = pp * t**2 + var("P", i, 1) * t - 2 * (q * D[i] / F[i] + var("N", i, 0))
        big = (
            var("Q", i, 4) * t**4
            + var("Q", i, 3) * t**3
            - D[0] * w1
            - D[i] * w0 / F[i]
            - var("V", i, 0)
        )
        check(prop[i], i, 0, 4, sp.Poly(sp.expand(big), t).nth, raw)
        check(
            prod[i],
            i,
            1,
            7,
            sp.Poly(p0 * Q1 + q0 * P1 + (pp + var("Q", i, 4)) * t**7, t).nth,
        )
    q3 = sum(var("Q", 3, l) * t**l for l in range(1, 4))
    # The entire first residue is zero after its two linear systems.
    zero = {
        var(i, 1, w): 0 for i, nc in zip("DNPQV", [2, 1, 3, 5, 1]) for w in range(nc)
    }
    for l in range(1, 8):
        order_at_least(co(prod[1], l).subs(zero), scale(1, l), 8)
    for l in range(5):
        order_at_least(co(prop[1], l).subs(zero), raw(1, l), 8)
    cross = (var("P", 1, 0) * var("Q", 2, 0) + var("P", 2, 0) * var("Q", 1, 0)) / h0
    expected = L * r * var("Q", 0, 0) + L**2 * be * h + cross
    order_at_least(
        prod[3].subs({t: 0, var("Q", 3, 0): 0}) - scale(3, 0) * expected, scale(3, 0), 8
    )
    check(
        prop[3],
        3,
        0,
        3,
        lambda l: co(q3 - D[0] * (h * t + r - 2 * q * h) - h * w0, l),
        raw,
        zero,
    )
    small = p0 * (var("Q", 3, 1) * t + var("Q", 3, 0))
    check(
        prod[3],
        3,
        0,
        6,
        lambda l: (
            co(small, l) if l <= 4 else [var("Q", 3, 2) + r, var("Q", 3, 3) + h][l - 5]
        ),
        zero=zero,
    )


def pivots():
    D = t**2 + d * t + e
    W = sp.div(t**5, D, t)[0]
    assert sp.expand(W - (t**3 - d * t**2 + (d * d - e) * t + 2 * d * e - d**3)) == 0
    assert (
        sp.expand(
            W
            + D * (t + r - d)
            - (2 * t**3 + (r - d) * t**2 + d * r * t + e * (d + r) - d**3)
        )
        == 0
    )
    s, b0, r0, c0 = sp.symbols("s b0 r0 c0")
    big = (s * t + b0) * W + D * (r0 * t**2 - d * (s * t + b0) - 2 * c0) + r0 * t**4
    mat = sp.Matrix([sp.expand(big).coeff(t, i) for i in range(1, 5)]).jacobian(
        [s, b0, c0, r0]
    )
    assert sp.expand(mat.det() - 16 * d**3) == 0
    P = t**3 + a * t**2 + b * t
    Q = sp.div(t**8, P, t)[0]
    assert sp.expand(Q.subs(t, 0) + a * (a**2 - b) * (a**2 - 3 * b)) == 0
    cols = [Q, t * Q, P, t * P, t**2 * P, t**3 * P]
    mat = sp.Matrix([[sp.expand(f).coeff(t, i) for f in cols] for i in range(1, 7)])
    disc = (a**4 - 2 * a * a * b) ** 2 + 2 * a**4 * b**2 + 9 * b**4
    assert sp.expand(mat.det() ** 2 - disc**2) == 0


if __name__ == "__main__":
    target()
    diagram()
    pivots()
    print("Two-scale target, source, all initial rows and transverse pivots checked.")
