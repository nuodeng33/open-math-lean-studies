import sympy as sp

from double_four44 import B, C, add, mu, prod, sym, zero

e, o = sp.symbols("eps o")
h, v, b, j, k = sp.symbols("h v b j k")
s, a, t, R, L, nu = sp.symbols("s a t R L nu")
c, d, r, l = sp.symbols("c d r l")
x, X, y, Y, p, P, q, Q = sp.symbols("x X y Y p P q Q")
alpha, beta = sp.symbols("alpha beta")
H = {8: 1, 6: e * h, 5: e * v, 3: 7 * h * v * e**2 / 3}
T = {12: 1, 10: -h * e / 3, 9: -v * e / 3, 7: -h * v * e**2 / 3, 6: b, 5: j, 3: k * e}
C0 = {4: c, 2: x, 1: y}
C1 = {4: d, 2: X, 1: Y}
E0 = {4: r, 2: p, 1: q}
E1 = {4: l, 2: P, 1: Q}
HH = prod(H, H)
W0 = sym("F", (8, 6, 5, 4, 3, 2, 1, 0))
W1 = sym("G", (8, 6, 5, 4, 3, 2, 1, 0))
W0[2] /= e
W1[2] /= e
U0 = add((1, prod(H, C0)), (alpha, T), (1, W0))
U1 = add((1, prod(H, C1)), (beta, T), (1, W1))
U0H = add((1, HH), (1, U0))
U1H = add((1, HH), (1, U1))
I = add(
    (1, prod(add((s, H), (1, E0)), U1)),
    (1, prod(add((t, H), (1, E1)), U0)),
    (1, prod(HH, add((1, E0), (1, E1)))),
)
J = add(
    (L, prod(HH, H)),
    (1, prod(T, add((a, U0), (1, prod(H, add((s, E1), (t, E0)))), (1, prod(E0, E1))))),
)
K = add((R, HH), (a, prod(T, add((s, H), (1, E0)))))
parts = prod(U0H, U1H), prod(T, I), prod(T, J), prod(T, T, K)


def clean(z):
    return sp.expand(sp.sympify(z).xreplace({mu: nu * e, B: 0, C: 0}))


def row(n, d):
    return sp.expand(
        sum(clean(ff[n]) * e ** (i - d) for i, ff in enumerate(parts) if ff[n] != 0)
    )


axes = [v, j, k, y, Y, q, Q]
odd = axes + [W0[1], W1[1], W0[3], W1[3], W0[5], W1[5]]


def support():
    high = {
        38: (3, 3 * b + p),
        37: (3, 3 * j + q),
        36: (2, L + alpha + c + l - r),
        35: (4, b * v + h * j - h * q + 3 * k - p * v),
        34: (2, P - p + x),
        33: (2, Q - q + y),
        32: (0, 1),
        30: (1, P + X + 4 * h + p - x),
        29: (1, Q + Y + 4 * v + q - y),
        26: (0, X + x),
        25: (0, Y + y),
    }
    for slot, (i, z) in high.items():
        expr = row(slot, i)
        assert expr.is_polynomial(e)
        zero(expr.coeff(e, 0).subs({s: 1, t: -1, a: 1}) - z)
    for slot, i in ((27, 2), (23, 1)):
        expr = row(slot, i)
        assert expr.is_polynomial(e)
        desired = a * W0[3] if slot == 27 else t * W0[3] + s * W1[3]
        zero(expr.coeff(e, 0).subs(dict.fromkeys(axes, 0)) - desired)
    for slot, i in ((37, 3), (35, 4), (33, 2), (29, 1), (25, 0), (27, 2), (23, 1)):
        expr = row(slot, i)
        restricted = dict.fromkeys(axes + [W0[3], W1[3], W0[5], W1[5]], 0)
        u = sp.expand(expr.subs(restricted))
        zero(u.coeff(e, 0))
        zero(u.coeff(e, 1))
        u = sp.expand(expr.subs(dict.fromkeys(odd, 0)))
        zero(u)
    assert not row(35, 4).has(*[W0[i] for i in (1, 3, 5)], *[W1[i] for i in (1, 3, 5)])
    print("Divided upper rows, cubic pivots and parity orders checked")


def blocks():
    # F_i - W_i in the chart, W_i the block of size at most 8.
    for i, delta, Fi, Ei, Wi, Ci in [(0, s, U0H, E0, W0, C0), (1, t, U1H, E1, W1, C1)]:
        Z = add(
            (1, Fi),
            (e, prod(T, add((delta, H), (1, Ei)))),
            (a * e**2 * i, prod(T, T)),
            (-1, Wi),
        )

        def coeffs(idx, Z=Z):
            return clean(Z[idx])

        zero(coeffs(15).subs(dict.fromkeys(axes, 0)))
        for idx, ord0 in [
            (7, 1),
            (9, 1),
            (11, 1),
            (13, 1),
            (15, 3),
            (17, 2),
            (19, 4),
            (21, 3),
            (23, 4),
        ]:
            w = coeffs(idx)
            if idx == 9:
                w -= Ci[1]
            zero(w.subs(dict.fromkeys(axes, 0)))
            for j0 in range(ord0):
                zero(sp.expand(w).coeff(e, j0))
        for idx, ord0 in [(10, 1), (14, 1), (18, 2), (22, 3)]:
            w = coeffs(idx)
            if idx == 10:
                w -= Ci[2]
            for j0 in range(ord0):
                zero(sp.expand(w).coeff(e, j0))
        zero(coeffs(16).subs(e, 0) - 1)
        zero(coeffs(20) - delta * e - i * a * e**5 * h**2 * nu / 9)
        zero(coeffs(24) - a * e**2 * i)
        zero(coeffs(23))
    print(
        "Orders for the reduced factor blocks and the two leading pure coefficients checked"
    )


def ratios():
    e1, e2 = 1 - sp.sqrt(3) / 2, 1 + sp.sqrt(3) / 2
    k1, k2 = 1 / (sp.Rational(1, 2) - e1), 1 / (sp.Rational(1, 2) - e2)
    zero(sp.radsimp(k1 + k2 - 2))
    print("Opposite positions give sum of difference multipliers 2")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    support()
    blocks()
    ratios()
