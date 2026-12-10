"""Exact algebra spot checks for TIED-FLOW.md. Uses the standard library."""

from fractions import Fraction as Q
from math import prod


def fast_flow_checks():
    for initial in [(7, 2), (5, 0, 3), (0, 1, 3, 7, 2)]:
        winner = initial.index(max(initial))
        for step in range(2 * len(initial) + 1):
            s = Q(step, max(initial) * (2 * len(initial) + 1))
            factors = [1 - a * s for a in initial]
            slopes = [
                a * prod(f for j, f in enumerate(factors) if j != i)
                for i, a in enumerate(initial)
            ]
            for i, a in enumerate(initial):
                derivative = -a * sum(
                    initial[j] * prod(f for t, f in enumerate(factors) if t not in (i, j))
                    for j in range(len(initial)) if j != i
                )
                assert derivative * (8 * prod(factors)) == -8 * slopes[i] * (sum(slopes) - slopes[i])
        endpoint = Q(1, initial[winner])
        for i, a in enumerate(initial):
            limit = a * prod(1 - other * endpoint for j, other in enumerate(initial) if j != i)
            assert (limit > 0) == (i == winner)


def active_moments(a, b, q):
    """Return E[X^j 1_{aX+b>0}] for j=0,1,2, including the atom."""
    lower = max(Q(0), min(Q(1), -b / a))
    moments = [q * (1 - lower ** (j + 1)) / (j + 1) for j in range(3)]
    if b > 0:
        moments[0] += 1 - q
    return moments


def scalar_checks():
    for a in [Q(1, 4), Q(1, 2), Q(1), Q(5, 2)]:
        for b in [-2 * a, -a, -3 * a / 7, Q(0), Q(2, 3)]:
            for q in [Q(1, 10), Q(2, 3), Q(9, 10)]:
                p, x, xx = active_moments(a, b, q)
                da = 2 * ((a - 1) * xx + b * x)
                db = 2 * ((a - 1) * x + b * p)
                dissipation = (a - 1) ** 2 * xx + 2 * (a - 1) * b * x + b * b * p
                assert (a - 1) * da + b * db == 2 * dissipation
                if b <= -a:
                    predicted = Q(0)
                elif b < 0:
                    r = -b / a
                    predicted = q * (1 - r) * (a - 1 - (a + 1) * r)
                else:
                    predicted = 2 * b + q * (a - 1)
                assert predicted == db


if __name__ == "__main__":
    fast_flow_checks()
    scalar_checks()
    print("PASS: pure penalty flow and survivor, scalar dissipation and row derivatives (exact rationals)")
