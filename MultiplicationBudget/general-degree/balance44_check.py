"""Independent Newton-sum verification of the subset products of BALANCE-44."""

from math import comb, factorial

import sympy as sp
from flint import fmpq as Q
from flint import fmpq_poly as Poly

from balance44 import detpoly


def subsets(n, value, reciprocal):
    N = comb(9, n)
    # Descending coefficients of the two degree-nine equations, omitting x^9.
    if reciprocal:
        a = [1] + [0] * 7 + [-value]
    else:
        a = [-1] + [-value * comb(9, j) * (-9) ** j / 9**9 for j in range(7, -1, -1)]
    power = [Q(9)]
    for k in range(1, N + 1):
        power.append(
            -sum(c * power[k - j] for j, c in enumerate(a, 1) if j < k)
            - (k * a[k - 1] if k <= 9 else 0)
        )
    # [t^l] e_j(exp(t r_i)) equals the lth subset power sum divided by l!.
    powers = [None] + [
        Poly([Q(power[k]) * i**k / factorial(k) for k in range(N + 1)])
        for i in range(1, n + 1)
    ]
    e = [Poly([1])]
    for j in range(1, n + 1):
        e.append(
            (
                sum((-1) ** (i - 1) * e[j - i] * powers[i] for i in range(1, j + 1))
                / Q(j)
            ).truncate(N + 1)
        )
    return e[n]


def product(E, n, mu, reciprocal):
    N = comb(9, n)
    shift = (n - 8 * mu / 3) * (-1 if reciprocal else 1)
    assert E[0] == N
    # Translate by the desired value, recover the elementary symmetric product.
    f = (E * Poly([(-shift) ** j / factorial(j) for j in range(N + 1)])).truncate(N + 1)
    p = [(-1) ** (k - 1) * f[k] * factorial(k) if k else 0 for k in range(N + 1)]
    e = [Q(1)]
    for k in range(1, N + 1):
        e.append(sum(p[i] * e[k - i] for i in range(1, k + 1)) / k)
    return e[N]


def formulas():
    r, a, y, q, t = sp.symbols("r a y q t")
    Q9 = 9**9 * (q**9 - q**8) - y * sum(comb(9, i) * (-9 * q) ** i for i in range(8))
    assert (
        sp.factor(
            Q9.subs(y, 9**9 / (9**9 - 8**8 * a))
            .subs(q, 1 / (8 * r + 9))
            .subs(a, r**9 / (r + 1))
        )
        == 0
    )
    assert sp.factor((r + 1) / (r * (8 * r + 9)) - (1 / r + 1 / (8 * r + 9)) / 9) == 0
    C = 3 / (9 - t)
    B = C**3 * t * (1 - t) / 3
    assert sp.factor(C.subs(t, r / (r + 1)) - 3 * (1 - 1 / (8 * r + 9)) / 8) == 0
    assert sp.factor(sp.diff(C, t) * t * (1 - 8 * t / (9 - t)) - 3 * B) == 0
    assert sp.factor(-sp.diff(C, t) * t * (8 * C - 3) - B) == 0
    print("Quartet, derivative and reciprocal identities verified")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    formulas()
    for reciprocal, n, mu in [
        (False, 6, Q(2)),
        (False, 5, Q(2)),
        (True, 6, Q(2)),
        (True, 5, Q(2)),
        (False, 5, Q(3, 2)),
        (False, 4, Q(3, 2)),
    ]:
        v = Q(-2, 7)
        val = product(subsets(n, v, reciprocal), n, mu, reciprocal)
        assert val == detpoly(n, mu, reciprocal)(v)
        print(
            "Exact Newton and determinant products agree at -2/7",
            n,
            str(mu),
            "reciprocal" if reciprocal else "q",
        )
