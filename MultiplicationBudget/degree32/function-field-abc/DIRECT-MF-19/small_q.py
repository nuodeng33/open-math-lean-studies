"""Check both small positive q quintics and the first surviving Y6 coefficient."""

from math import prod

import sympy as sp
from fourteen import V, equations
from fourteen import a as aa
from fourteen import b as bb

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

# K=t, original U,G are U/t,G/t. B_i from FOURTEEN is R_i/t.
vars0 = sp.symbols(" ".join(str(z).replace("B", "R") for z in V))
K, U, W, L, G, b, a = vars0[:7]
x, y, z = vars0[21], vars0[20], vars0[18]
r11, J, I, tau = (vars0[i] for i in (30, 32, 33, 34))
s7, s9 = vars0[14], vars0[16]


def pair(f, order):
    rows = [[], []]
    for m, c in f.to_dict().items():
        d = order + int(m[0] - m[1] - m[4] - sum(m[22:35]))
        assert d >= 0
        if d < 2:
            rows[d].append(
                sp.Rational(str(c))
                * prod(vars0[i] ** int(k) for i, k in enumerate(m) if i and k)
            )
    return [sp.Add(*v) for v in rows]


def affine(f, j, pivot):
    assert sp.cancel(f.diff(j) - pivot) == 0, (j, sp.factor(f.diff(j)), pivot)
    return sp.factor(-f.subs(j, 0) / pivot)


def check_polynomial(z, denom, lead, w, guards):
    p = sp.cancel(z * denom)
    assert sp.fraction(p)[1] == 1
    assert sp.Poly(p, b).degree() == 5 and sp.factor(sp.Poly(p, b).LC() - lead) == 0
    assert not p.has(s7)
    assert sp.factor(p.diff(r11) - denom) == 0
    # In both tests one rational specialization suffices for open nonvanishings.
    vals = {
        s: sp.Integer(((11 * i * i + 5 * i + 2) % 37) - 18)
        for i, s in enumerate(vars0)
        if s != b
    }
    pol = sp.Poly(p.subs(vals), b)
    assert pol.degree() == 5 and pol.gcd(pol.diff()).degree() == 0
    num, den = sp.fraction(w)
    H = sp.Poly((num * den * guards).subs(vals), b)
    assert pol.gcd(H).degree() == 0
    print("Specialized quintic:", pol.as_expr())


def verify():
    r, _ = equations()
    # Positions 3,4,6 below are P5,P3,P6, with the 12th readout already absorbed.
    raw = (
        r[0],
        r[2],
        r[3] + 2 * bb * r[1] + 2 * aa * r[2],
        r[4] + r[5],
        r[7] / 2,
        r[1],
        r[4],
    )
    v0, v1 = zip(*(pair(f, i) for f, i in zip(raw, (1, 2, 2, 3, 3, 2, 3))))
    e11, e9, e7, p5, p3, e10, p6 = v0
    d = 3 * b - y
    h = 5 * b - y
    assert sp.expand(e9 - U * (d * U - tau)) == 0
    assert sp.expand(e10 - U * (2 * G - (x - a) * U)) == 0
    u = tau / d
    g = affine(e7.subs(U, u), G, (b + y) * u)
    assert (
        sp.factor(
            g
            - (d * J + tau * (z + x * y - 2 * y * a - 4 * x * b + 7 * a * b))
            / (d * (b + y))
        )
        == 0
    )
    l = affine(p3.subs(U, u).subs(G, g), L, (b - y) * d * u**3 / 2)
    assert not l.has(W)
    w = affine(p5.subs(U, u).subs(G, g).subs(L, l), W, -2 * u**3)
    e = sp.factor(e11.subs({U: u, L: l, W: w}))
    guards = tau * d * h * b * (b - y) * (b + y)
    check_polynomial(e, 4 * tau * d**2 * (b + y) ** 2, 45 * I * tau, w, guards)
    # Now also match Y10.
    ax = affine(e10.subs({U: u, G: g}), a, 3 * tau**2 * h / (d**2 * (b + y)))
    assert (
        sp.factor(
            ax
            - ((2 * y - 6 * b) * J - tau * (2 * z + x * y - 9 * x * b)) / (3 * tau * h)
        )
        == 0
    )
    e = sp.factor(e.subs(a, ax))
    check_polynomial(
        e, 12 * tau * d**2 * h**2, 3375 * I * tau, sp.factor(w.subs(a, ax)), guards
    )
    # A polynomial cancellation valid before e7,p3,p5 are solved.
    f = (b - y) * (p6 - p5) + 4 * p3
    assert not sp.expand(f.subs(tau, d * U))
    # First correction along e9(t)=0. No first-order solution of the other rows is needed.
    t1 = (b - y) * (v1[6] - v1[3]) + 4 * v1[4] + f.diff(tau) * v1[1] / U
    sub = {tau: d * U}
    sub[J] = affine(e7.subs(sub), J, -U)
    sub[s9] = affine(p3.subs(sub), s9, (y - b) * U**3 / 2)
    sub[W] = affine(p5.subs(sub), W, -2 * U**3)
    sub[r11] = affine(e11.subs(sub), r11, 1)
    reduced = sp.cancel(t1.subs(list(reversed(list(sub.items())))) / (4 * sub[W]))
    assert sp.factor(reduced.diff(s7) + U**2) == 0
    assert sp.fraction(reduced)[1].is_number
    print("First corrected sixth row slope:", sp.factor(reduced.diff(s7)))


def infinity_test():
    from common_projection import make_rows
    from fourteen import B, S, divide, one, product, zero
    from fourteen import G as raw_G
    from fourteen import L as raw_L
    from fourteen import U as raw_U
    from fourteen import W as raw_W

    f, _, _, _, p5, p3, _, h, _ = make_rows()
    T = f.derivative(3).derivative(3)
    v = []
    for row in (p5, p3):
        v.append([row.derivative(4).derivative(4).derivative(i) / 2 for i in (1, 2, 3)])
    cross = [
        v[0][(i + 1) % 3] * v[1][(i + 2) % 3] - v[0][(i + 2) % 3] * v[1][(i + 1) % 3]
        for i in range(3)
    ]
    alpha, beta = S[14] - 4 * aa, S[13] - 4 * bb
    assert cross == [T * (alpha * (beta - bb) - T), T * beta * (beta - bb), T * beta]
    assert 2 * T * cross[0] * cross[1] - T**2 * cross[2] ** 2
    assert cross[1] * alpha - cross[0] * beta == T**2 * beta
    # Rebuild C before the twelfth term is absorbed and check the four affine coefficients.
    e = [zero, bb, aa, zero, one]
    d0 = divide(S, e)[0]
    z0 = divide(S, product(e, e))[0]
    for i in (0, 1, 2, 4):
        d0[i] = z0[i] = zero
    F = d0[:]
    for i, x0 in enumerate(z0):
        F[i] -= raw_L * x0
    F[6] += raw_U
    F[5] += raw_W
    F[3] += h
    top, left = divide(product(F, F), S)
    P = F[:]
    P[4] = raw_G
    P[2] = aa * raw_G + V[0] * alpha / 8 - (left[14] + B[14]) / 2
    P[1] = bb * raw_G + V[0] * beta / 8 - (left[13] + B[13]) / 2
    m = [x0 / 2 for x0 in top]
    m[0] += raw_G - V[0] / 8
    C = product(P, P)
    for i, x0 in enumerate(product(S, m)):
        C[i] -= 2 * x0
    for i, x0 in enumerate(product(m, m)):
        C[i] -= V[0] * x0
    ell = f.derivative(3)
    for i, z in (
        (12, zero),
        (10, 2 * raw_U),
        (9, 2 * raw_W),
        (7, 4 * bb * raw_U + 4 * aa * raw_W + 2 * ell),
    ):
        assert C[i].derivative(4) + 2 * raw_L * F[i] == z
    assert C[8].derivative(4).derivative(4) == 2
    assert C[6].derivative(4).derivative(4) == 4 * aa
    print("The extra chart has a nonzero quadratic leading form on the open set")


if __name__ == "__main__":
    verify()
    infinity_test()
