"""Rational local tests for the height-weighted clock, not logistic dynamics."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from random import Random

from verify_o8_exclusive_clock import xs, ys, dot, gates, minus, L, B, sigma, v


def synthetic(rng, trial, stats):
    # u0 = 41(c-2)-nu/2, nu*u1 = u0 - nu*(c-p + 2(c-3)).
    nu = F(1, 12+trial)
    r = (F(1), -nu)
    u = ((-82-nu/2, 0, 41), (-82/nu+F(11, 2), 1, 41/nu-3))
    step = F(1, 10**10)
    anchor = r
    start = gates(u)
    err = max(-ys[i]*dot(x, anchor) for i, x in enumerate(start))
    assert err == nu/2
    tau = F(0)
    J = F(0)
    wrong_charge = F(0)
    H = F(0)
    for k in range(5):
        z = gates(u)
        beta = [F(rng.randint(1, 8), 2**18) if x[0] else F(rng.randint(3, 9), 200)
                for x in z]
        assert sum(beta) <= 1
        keep = [i for i, x in enumerate(z) if x[0]]
        separate = [i for i, x in enumerate(z) if x[1] and not x[0]]
        m = [y*dot(x, r) for x, y in zip(z, ys)]
        assert all(m[i] > 0 for i in keep)
        assert any(m[i] < 0 for i in separate)
        R0 = sum(beta[i] for i in keep)
        R1 = sum(b for b, x in zip(beta, z) if x[1])
        R = sum(beta[i] for i in keep+separate)
        p = R0+abs(r[1])*sum(beta[i] for i in separate)
        bad = max(z[i][1] for i in separate if m[i] < 0)
        assert 0 < p < R and 0 < bad < 1
        if trial > 10:
            assert r[1]**2*R1 + r[0]**2*R0 < F(1, 100)*R*dot(r, r)
        dr = tuple(step*sum(b*y*x[j] for b, x, y in zip(beta, z, ys)) for j in (0, 1))
        du = [tuple(step*r[j]*sum(b*y*x[d] for b, y, x, row in zip(beta, ys, xs, z)
                                   if row[j]) for d in range(3)) for j in (0, 1)]
        assert all(a*s > 0 and abs(a) <= 2 for a, s in zip(r, sigma))
        assert sum(s*dot(v, delta) for s, delta in zip(sigma, du)) >= step*p/2
        assert sum(dot(delta, delta) for delta in du) <= 8*B**2*step**2*p**2
        J += step*sum(beta[i]*ys[i]*dot(anchor, minus(z[i], start[i])) for i in keep)
        tau += step*p
        H += step*sum(beta[i]*max(0, -m[i]) for i in separate)
        wrong_charge += step*bad*R
        u = tuple(tuple(a+b for a, b in zip(row, d)) for row, d in zip(u, du))
        r = tuple(a+b for a, b in zip(r, dr))
        assert dot(anchor, minus(r, anchor)) >= J-err*tau-2*wrong_charge
        assert abs(J) <= 16*B**2*tau**2 and H <= 2*wrong_charge
        stats["signed comparisons"] += 1


def sequences(stats):
    # The bits encode large and small hinge pre-steps. Column zero is an anchor.
    for tail in product((0, 1), repeat=11):
        high = (0,)+tail
        intervals = []
        for i, flag in enumerate(high):
            if flag and not high[i-1]:
                end = next((k for k in range(i+1, len(high)) if not high[k]), len(high))
                intervals.append((i-1, end))
        assert all(b <= c for (_, b), (c, _) in zip(intervals, intervals[1:]))
        assert sum(b-a for a, b in intervals) <= 2*sum(high)
        assert all(sum(a <= i < b for a, b in intervals) == 1
                   for i, flag in enumerate(high) if flag)
        stats["anchor patterns"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rng = Random(613177)
    stats = Counter()
    for trial in range(60):
        synthetic(rng, trial, stats)
    sequences(stats)
    print(dict(stats))
