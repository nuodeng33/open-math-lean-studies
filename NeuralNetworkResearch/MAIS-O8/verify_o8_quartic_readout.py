"""Exact inequalities behind the quartic potential, including arbitrary sign pairs."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random

rng = Random(471833)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def state(a, gates, ys, bs, H, gamma, eta):
    # Rational masses are prescribed to check the stronger algebraic claim.
    # No formula for the logistic exponential enters this local claim.
    n2 = dot(a, a)
    assert n2 <= H*H and sum(bs) <= 1
    assert all(0 <= z <= H for row in gates for z in row)
    margins = [y*dot(a, z) for y, z in zip(ys, gates)]
    ell = min(bs)
    g, r, marks, masses = [], [], [], []
    for j in range(2):
        selected = [i for i, z in enumerate(gates) if z[j] > 0]
        deep = [i for i in selected if gates[i][j] >= gamma*abs(a[j])]
        marked = any(margins[i] <= 1 for i in deep)
        val = sum(bs[i]*ys[i]*gates[i][j] for i in selected)
        mass = sum(bs[i] for i in selected)
        x = sum(bs[i] for i in deep)
        if marked:
            assert x >= ell
        else:
            assert gamma*abs(a[j]*val) <= 2*n2*x+gamma**2*a[j]**2*mass
        g.append(val)
        r.append(x)
        marks.append(marked)
        masses.append(mass)
    d = sum(a[j]**2*masses[j] for j in range(2))
    e = sum((a[j]*r[j])**2 for j in range(2))
    q = dot(g, g)
    work = dot(a, g)
    debit = sum(abs(a[j]*g[j]) for j in range(2) if marks[j])
    assert 2*debit <= e/ell**2+q
    penalty = n2*debit
    if sum(marks) == 1:
        l = marks.index(True)
        j = 1-l
        price = H**2*(a[l]**2+n2*r[j]**2)/2
        assert n2*H*abs(a[l])*r[j] <= price <= H**2*(1/ell**2+1)*e
        penalty += price
    f = sum(r[j] for j in range(2) if not marks[j])
    assert n2*work+penalty+gamma*n2*d >= n2*f/2
    ap = [x+eta*z for x, z in zip(a, g)]
    assert dot(ap, ap)**2-n2*n2 >= 4*eta*n2*work
    return sum(marks), work < 0, bool(f)


def check():
    counts = Counter()
    for H in (2, 4, 10, 100):
        gamma = Q(1, 2*H**2)
        for signs in product((-1, 1), repeat=2):
            for k in range(250):
                a = [s*rng.choice([Q(H, 2), Q(1, H), Q(1, 8*H), Q(H, 3), Q(0)]) for s in signs]
                gates = [[rng.choice([Q(0), gamma*abs(a[j])/2, gamma*abs(a[j]),
                                      Q(H, 4), Q(H)]) for j in range(2)] for _ in range(4)]
                test = state(a, gates, [1, -1, 1, -1],
                             [Q(1, 4), Q(1, 7), Q(1, 23), Q(1, 193)],
                             Q(H), gamma, Q(1, H**4))
                counts[test] += 1
    assert all(sum(v for (x, _, _), v in counts.items() if x == n) for n in range(3))
    assert counts[1, True, True] and counts[1, False, True]
    print("marked rows, negative work, remaining deep input", sorted(counts.items()))
    print("total", sum(counts.values()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
