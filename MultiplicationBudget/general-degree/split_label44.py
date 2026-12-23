"""Verify elimination of the free scalar and of the labels on the cubic line."""

import sympy as sp

from double_four44 import zero


def model():
    W, c, z, e, A, B, R, lam = sp.symbols("W c z e A B R lam")
    f = z / c**3
    a = (2 * e - 3 * lam * z) / c**3
    T = c**4
    L = f + c * W
    S = sp.rem(L**3 * (a + lam * c * W) / 2, W**4 - A * W**2 - B * W - R, W)
    zero(sp.expand(S).coeff(W, 3) - e)
    zero(2 * T * sp.expand(S).coeff(W, 2) - lam * A * T * T - 6 * z * (e - lam * z))
    zero(
        2 * T * T * sp.expand(S).coeff(W, 1)
        - lam * B * T**3
        - (6 * e - 8 * lam * z) * z * z
    )
    print("Elimination of a on the depressed quartic algebra checked")


def shifted():
    U, A, B, C, W, e1, e2, e3, mu, t, z = sp.symbols("U A B C W e1 e2 e3 mu t z")
    K = C + A**2 / 4
    X = (W**2 - K) / B
    defect = sp.expand(B**2 * (X**2 - W - A / 2))
    zero(defect - (W**4 - 2 * K * W**2 - B**2 * W + K**2 - A * B**2 / 2))
    Y = e1 * X + e2 * (W + A / 2) + e3 * X * (W + A / 2)
    R = mu * (t * (W**2 - K) / 2 + z * (W + A / 2) / B)
    Z = sp.expand(Y - R)
    zero(Z.coeff(W, 3) - e3 / B)
    zero(Z.coeff(W, 2) - (e1 + A * e3 / 2) / B + mu * t / 2)
    zero(Z.coeff(W, 1) - e2 + K * e3 / B + mu * z / B)
    zero((W**2 - K - B * U).subs(W, U**2 - A / 2) - (U**4 - A * U**2 - B * U - C))
    print("Shift of the U^2 chart and the table correction checked")


def ray():
    lam, A, B, mu = sp.symbols("lam A B mu")
    H = lam * A + mu
    R = 4 * A**3 - sp.Rational(27, 2) * B**2
    zero(
        16 * (2 * lam * A - mu) ** 2 * H
        - (6 * lam) ** 3 * B**2
        - 16 * (lam**3 * R - 3 * lam * A * mu**2 + mu**3)
    )
    q = sp.sqrt(3) - 1
    zero(q**3 - 6 * q + 4)
    zero(
        (
            lam**3 * R
            - 3 * lam * A * mu**2
            + mu**3
            - lam * (6 * R - 3 * A * mu**2)
            - mu**3
            + 4 * R
        ).subs(lam, q)
    )
    zero(
        (6 * R - 3 * A * mu**2 - sp.Rational(3, 2) * (4 * R - mu**3))
        - sp.Rational(3, 2) * mu**2 * (mu - 2 * A)
    )
    X = sp.Symbol("X")
    zero(sp.discriminant(4 * X**3 - 2 * A * X - B, X) - 16 * (8 * A**3 - 27 * B**2))
    r = sp.symbols("r", real=True, nonzero=True)
    zero((8 * A**3 - 27 * B**2).subs({A: 6 * r**2, B: 8 * r**3}))
    zero((4 * A**3 - 27 * B**4).subs({A: 12 * r**4, B: 4 * r**3}))
    zero(
        (16 * (2 * lam * A - mu) ** 2 * H - (6 * lam) ** 3 * B**4).subs(
            {lam: q, A: 12 * r**4, B: 4 * r**3, mu: 24 * r**4}
        )
    )
    assert q > 0 and q < 1
    print("Cubic ray: discriminant and both rational exceptions checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    model()
    shifted()
    ray()
