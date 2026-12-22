"""Supplementary exact checks for COMMON-LABEL.md.
Uses one ordinary rational algebraic trial with both mark signs variable.
"""

from sympy import QQ, Poly, Symbol
from sympy import Rational as Q

X = Symbol("X")
if not __debug__:
    raise RuntimeError("enable assertions")


def p(f):
    return Poly(f, X, domain=QQ)


L = p(X**4 + 2 * X**2 + 3 * X)
H = p(X**8 + 3 * X**6 + 2 * X**5 + 4 * X**3 + 2 * X)
T = H * L
E = [p(X**j) for j in [4, 2, 1, 0]]
V = [T, H, *E]


def mix(cols, vals):
    return sum((f.mul_ground(q) for f, q in zip(cols, vals, strict=True)), p(0))


def triple(P):
    n = P.degree()
    return P.nth(n - 2), P.nth(n - 3), P.nth(n - 5) - P.nth(n - 2) * P.nth(n - 3)


def combine(*pairs):
    return tuple(
        sum(u * a for u, a in zip(row, [b for _, b in pairs]))
        for row in zip(*[triple(P) for P, _ in pairs])
    )


m = H * 3 + L + E[1] * 2 - E[2] * 3
n = L * 2 + E[1] + E[2] * 5
v0 = mix(V, [1, 3, -1, 1, 5, 2])
for K in [Q(-4), Q(4)]:
    for K2 in [Q(-9), Q(9)]:
        P1 = (T + m) ** 2 - (H + n) ** 2 * K
        P2 = (T - H + E[1]) ** 2 - (H - L + E[2]) ** 2 * K2
        G = (P2 - P1).mul_ground(1 / (P2 - P1).nth(20))
        S = P1 + v0
        F = P1 + G * 3 + mix(V, [1, 2, 3, 4, 5, 6])
        J = p(0)
        w = p(0)
        ys = [2, -1, -3, 4, 2, 3, 1, 7, -2]
        rows = [36, 32, 28, 26, 25, 24, 12, 8, 1]
        for i, (target, row) in enumerate(zip(ys, rows)):
            delta = target - (F * (G + J) + w).nth(row)
            if i < 6:
                J += V[i] * delta
            else:
                w += [T, H, E[2]][i - 6] * delta
        Y = F * (G + J) + w
        assert [Y.nth(i) for i in rows] == ys
        Y2 = Y + S
        assert Y2 == (F - p(3)) * (G + J + p(1)) + w + v0 - (
            F - P1 - G * 3
        ) + J * 3 + p(3)
        assert Y.nth(42) - Q(3, 2) * S.nth(22) == 3
        assert triple(Y) == triple(Y2) == combine((H, 4), (L, 3))

        u = H.nth(6)
        c = Y.nth(0)
        Db = T + mix([H, *E], [1, -4, 2, -7, 9])
        alpha = Q(3)
        beta = c / u**4
        W = alpha * P1 + beta * G + alpha * v0
        Z56 = Db * (Y - c) + alpha * S + beta * G
        assert Z56 == Db * (Y - c) + W and Z56.degree() == 56
        assert W.nth(24) == alpha
        assert (W - P1 * alpha).nth(20) * u**4 == c
        assert (W - P1 * alpha - G * beta).mul_ground(1 / alpha) == v0

        def y(i, wt, rows=rows, ys=ys, u=u):
            row = rows[i - 1]
            k = wt - (44 - row)
            assert k % 2 == 0
            return u ** (k // 2) * ys[i - 1]

        D = H + mix(E, [y(1, 4), y(2, 6), y(5, 7), y(3, 8)])
        Zc = S * D + mix([T, *E], [y(4, 20), y(6, 28), y(7, 30), y(9, 31), y(8, 32)])
        phi = E[0] + E[1] * (2 / u) + E[2] * (5 / u**2)
        Ba = mix([H, *E[:3]], [1 / u, y(4, 8), y(6, 10), y(9, 11)])
        Ca = mix(V, [y(1, 4), y(2, 8), y(3, 12), y(7, 14), y(5, 15), y(8, 16)])
        Za = (phi * (T + m) + Ca) ** 2 - (T + Ba) ** 2 * K + v0 * K
        assert triple(Za) == combine((H, 2), (L, 2), (phi, 2))
        for sign in [1, -1]:
            Pb = T + mix(
                [H, *E], [sign * K / u**2, y(1, 8), y(2, 10), y(5, 11), y(3, 12)]
            )
            Ub = mix(V[:5], [y(4, 8), y(6, 12), y(7, 16), y(8, 18), y(9, 19)])
            Zb = ((T + m) * (H + n) + Ub) * Pb + v0 * K
            assert triple(Zb) == triple(Zc) == combine((H, 3), (L, 2))
print(
    "All four sign choices: two scalar endpoints, nine triangular pivots, and all descending heads and the 56 readout conversion verified."
)
