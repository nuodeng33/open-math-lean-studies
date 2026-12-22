"""Symbolic identities for the homogeneous example and the uniform-shell argument."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb

import sympy as sp

if not __debug__:
    raise RuntimeError("enable assertions")


def check_angles():
    t, u = sp.symbols("t u")
    P = t**6 + 10 * t**5 - 2 * t**4 - 2 * t**2 - 10 * t + 1
    V = t**2 * (1 - t**2)
    J = sp.expand(P * sp.diff(V, t) - sp.diff(P, t) * V)
    C = u**3 + 4 * u**2 - 2 * u + 2
    assert sp.simplify(J - 2 * t**5 * ((u + 1) * C).subs(u, t - 1 / t)) == 0
    assert sp.discriminant(C, u) == -812 and C.subs(u, -4) > 0
    assert (P.subs(t, 1), P.subs(t, 0), P.subs(t, -1)) == (-2, 1, -2)
    assert sp.simplify(t**6 * P.subs(t, -1 / t) - P) == 0
    assert sp.simplify(t**6 * V.subs(t, -1 / t) + V) == 0
    assert sp.simplify((P / V).subs(t, (sp.sqrt(5) - 1) / 2) + 10 * sp.sqrt(5)) == 0
    print("PASS: sextic angular derivative, discriminant, symmetry and critical value.")


def check_moments():
    cases = 0
    for n in range(2, 12):
        for a in (
            [n - 1] + [-1] * (n - 1),
            [2 * i - (n - 1) for i in range(n)],
            [i**2 for i in range(1, n)] + [-sum(i**2 for i in range(1, n))],
        ):
            assert sum(a) == 0 and any(a)
            A2 = sum(x * x for x in a)
            A4 = sum(x**4 for x in a)
            for r in range(1, n // 2 + 1):
                X = [sum(c) for c in combinations(a, r)]
                p1, p2, p3, p4 = [
                    Q(comb(r, i), comb(n, i)) if i <= r else 0 for i in range(1, 5)
                ]
                assert Q(sum(x * x for x in X), len(X)) == (p1 - p2) * A2
                assert (
                    Q(sum(x**4 for x in X), len(X))
                    == (p1 - 7 * p2 + 12 * p3 - 6 * p4) * A4
                    + 3 * (p2 - 2 * p3 + p4) * A2**2
                )
                for sign in (-1, 1):
                    assert Q(sum(sign * x > 0 for x in X), len(X)) >= p1 / 32
                cases += 1
    print(
        "PASS:",
        cases,
        "small shell examples with exact moments. The universal result uses the proof.",
    )


if __name__ == "__main__":
    check_angles()
    check_moments()
