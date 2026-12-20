"""Two roots escaping as the flag h tends to zero.
python -B b_seven_escape.py; imports B-SEVEN's purely combinatorial support."""

from math import factorial

import sympy as sp
from b_seven import allowed, dot, field_witness, fixed, rows

A, B, k, l, h, sigma, H, eps = sp.symbols("A B k l h sigma H eps")
u, v, d, w, s, e, t, X, Y = sp.symbols("u v d w s e t X Y")
p = A - 2 * k
q = B - 2 * l
C = p * q
chi = h + A * l + B * k - 2 * k * l
flags = (u, v, d, w, s, e, t)
rates = (5, 5, 5, 12, 10, 10, 20)
weights = (4, 6, 7, 8, 10, 11, 12)


def coef(m):
    n = sum(m)
    j = sum(m[:4])
    gap = 33 - dot(weights, m)
    if gap == 9:
        assert m == (0, 0, 0, 0, 0, 0, 2)
        return -sigma / 2
    assert gap in (0, 2, 3, 5)
    a, b, g = A + k, B + l, chi + A * l + B * k
    # Formula (3), with the unused order-four slot set to 0: no order-one terms.
    f = [1, 0, A + 2 * a, B + 2 * b, 0, 2 * g + 2 * a * b + chi + 2 * a * B + 2 * b * A]
    g0 = [1, 0, -n * a, -n * b, 0, -n * g + n * (n + 1) * a * b]
    g1 = [1, 0, j * k, j * l, 0, j * (j - 1) * k * l]
    c = sum(
        f[i] * g0[r] * g1[gap - i - r]
        for i in range(gap + 1)
        for r in range(gap - i + 1)
    )
    return (
        sp.Rational(
            (-1) ** (n + 1) * factorial(n - 1), sp.prod(factorial(j) for j in m)
        )
        * c
    )


def check():
    top = {j: 0 for j in (40, 41, 42)}
    numbers = {j: 0 for j in top}
    for m in rows():
        if not allowed(m) or dot(m, rates) < 40:
            continue
        for i, j in enumerate(m):
            if j:
                assert fixed(i, m[:i] + (j - 1,) + m[i + 1 :])
        r = dot(m, rates)
        numbers[r] += 1
        top[r] += coef(m) * sp.prod(x**n for x, n in zip(flags, m))
    print("numbers of monomials by weight", numbers)
    z = (
        (top[42] + eps * top[41] + eps**2 * top[40])
        .subs({h: H * eps**2, v: (A - k) * u + eps * X, d: (B - l) * u + eps * Y})
        .expand()
    )
    assert z.coeff(eps, 0) == z.coeff(eps, 1) == 0
    F = z.coeff(eps, 2)
    assert (
        sp.expand(
            F
            - (
                2 * C * t * u**4
                + (p * Y + q * X) * w**3
                - 3 * (p * e + q * s) * t * u**2
                + 3 * H * t * u**2 * w
                - 6 * X * Y * t * w
                + 2 * e * s * t
                - sigma * t**2 / 2
            )
        )
        == 0
    )
    subs = {
        X: p * w**2 / (6 * t),
        Y: q * w**2 / (6 * t),
        e: 3 * q * u**2 / 2,
        s: 3 * p * u**2 / 2,
    }
    assert all(sp.cancel(F.diff(x).subs(subs)) == 0 for x in subs)
    assert sp.factor(sp.hessian(F, tuple(subs)).det() - 144 * t**4 * w**2) == 0
    G = (
        C * w**5 / (6 * t)
        - 5 * C * t * u**4 / 2
        + 3 * H * t * u**2 * w
        - sigma * t**2 / 2
    )
    assert sp.cancel(F.subs(subs) - G) == 0
    f1 = u**2 - 3 * H * w / (5 * C)
    f2 = w**3 + 54 * H**2 * t**2 / (25 * C**2)
    f3 = t - 63 * H**2 * w**2 / (50 * C * sigma)
    assert sp.cancel(G.diff(u) + 10 * C * t * u * f1) == 0
    assert sp.cancel(G.diff(w) - 3 * H * t * f1 - 5 * C * w * f2 / (6 * t)) == 0
    assert (
        sp.cancel(
            G.diff(t) + 5 * C * f1**2 / 2 + C * w**2 * f2 / (6 * t**2) + sigma * f3
        )
        == 0
    )
    D = sp.Matrix([f1, f2, f3]).jacobian([u, w, t]).det()
    assert (
        sp.cancel(
            D
            + 2 * u * w**2
            - 8 * u * f2 / w
            + 8 * u * (54 * H**2 * t / (25 * C**2)) * f3 / w
        )
        == 0
    )
    print(
        "leading cancellations, stationary equations, Schur block and simple roots OK"
    )


if __name__ == "__main__":
    check()
    field_witness(2655)
