"""LABEL-DISPARITY.md. Rational fragments and finite logistic checks."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import exp
from random import Random

rng = Random(836951)
stats = Counter()


def gaps():
    for J, n in product((8, 41, 1000), (16, 25, 36)):
        values = [Q(1, 2*J**j) for j in range(n-1)]+[Q(1)]
        for trial in range(12):
            if trial:
                values = [Q(1)]+[Q(1, rng.randint(1, J**n)) for _ in range(n-1)]
            a = next(Q(1, J**j) for j in range(n+1)
                     if not any(Q(1, J**(j+1)) < v < Q(1, J**j) for v in values))
            assert a >= Q(1, J**n)
            assert all(v <= a/J or v >= a for v in values)
            stats["height gaps"] += 1


def phi(x):
    if x < 0:
        return -phi(-x)
    if x < 1:
        return x*x/2
    u = min(x, Q(2))
    return u*u-u**3/3-Q(1, 6)


def primitives():
    for k, l in product(range(-24, 25), repeat=2):
        x, y = Q(k, 8), Q(l, 8)
        f = abs(x)*min(1, max(0, 2-abs(x)))
        assert abs(phi(y)-phi(x)-f*(y-x)) <= (y-x)**2
        for r in (Q(1, 64), Q(1), Q(2)):
            diff = max(0, max(0, y)**2-r*r)-max(0, max(0, x)**2-r*r)
            assert diff >= 2*x*(x > r)*(y-x)
            stats["primitive pairs"] += 1


def residual(v):
    t = exp(-abs(v))
    return (t if v >= 0 else 1)/(1+t)


def orientations():
    # Normalize Z to one. b is v*Z. The other logit contributes at
    # most 1/4. Direct scalar tests, not simulated trajectories.
    tau = .02
    for ratio, b in product((tau, .1, .9, 1.), (2., 1e3, 1e5, 1e10)):
        for trial in range(30):
            heights = [ratio]+[rng.random()*ratio for _ in range(7)]
            other = [1.]+[rng.random() for _ in range(7)]
            wrong = sum(z*residual(-b*z+rng.uniform(-.25, .25)) for z in heights)/16
            correct = sum(z*residual(b*z+rng.uniform(-.25, .25)) for z in other)/16
            assert wrong >= .4*ratio/16 and correct <= 1/b
            if b >= 1e5:
                assert wrong-correct >= .2*tau/16
                stats["separated gradients"] += 1
            stats["oriented signs"] += 1
    for H, omega in product((1, 3, 15, 2500), (Q(1, 17), Q(1, 999))):
        xi = omega/H**8
        trial_budget = Q(1, H**2)
        D = H**2
        R = 11*H
        assert H*H <= R**2
        assert H**2*D == H**4
        assert H**8*xi == omega
        assert D/trial_budget == H**4
        stats["power checks"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    gaps()
    primitives()
    orientations()
    print(dict(stats))
