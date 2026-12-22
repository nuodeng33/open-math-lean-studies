"""Exact coordinate checks for the gap semigroup.
The integers compare all matrix units, not a sample of operators.
"""

from fractions import Fraction
from math import comb


def identity(n):
    # On the matrix unit taking entry b to a, P_i(t) is
    # comb(i,a)*(-1)**(i-a)*t**(i-a+b) if i>=a.
    # The conjugate has entry
    # comb(j,a)*(-1)**(j-a)*comb(b,k)*t**(j-a+b-k).
    # Terms share this power whenever they are nonzero.
    cases = 0
    for a in range(n + 1):
        for j in range(a, n + 1):
            for b in range(n + 1):
                for k in range(n + 1):
                    lhs = comb(j, a) * (-1) ** (j - a) * comb(b, k)
                    rhs = sum(
                        comb(j, v)
                        * comb(j - v, a)
                        * (-1) ** (j - v - a)
                        * comb(j - v - a + b, k - v)
                        for v in range(min(k, j - a) + 1)
                    )
                    assert lhs == rhs
                    cases += 1
    print(
        "Binomial translation formula verified for", cases, "nontrivial index choices."
    )


def gap_heads(a, b):
    # A normalized projection to b by matching binomial coordinates
    # has P_j = binom(b,j)/binom(a,j) in ordinary power coordinates.
    d = [Fraction(comb(b, i), comb(a, i)) for i in range(4)]
    assert d[1] == Fraction(b, a)
    assert d[3] * (a - 2) == (b - 2) * d[2]
    assert (
        d[3] * comb(a, 3)
        - (b - 2) * d[2] * comb(a, 2)
        + Fraction(b * (b - 1) * (b - 2), 3)
        == 0
    )
    print("Normalized head", a, "to", b, "checked.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    identity(32)
    for a in (32, 44, 56):
        for b in (32, 44, 56):
            if a != b:
                gap_heads(a, b)
