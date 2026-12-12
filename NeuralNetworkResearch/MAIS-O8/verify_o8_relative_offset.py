"""Step and product inequalities of RELATIVE-OFFSET-ESTIMATE.md."""
from fractions import Fraction as F
from itertools import product
from math import exp, log, log1p
from random import Random


def loss(x):
    return max(-x, 0.) + log1p(exp(-abs(x)))


def envelope():
    count = 0
    for scale in (1, 8, 256):
        for alpha, y, signed, b, z, error in product(
                (.5, .8, .9999, 1., 1.001, 1.7, 2.), (-1, 1),
                (-scale**2, -.5, 0, .2, 90, 10**6), (-4, -.1, 0., .25, 4),
                (0., .01, 10, 1000, 10**6), (-.75, 0., 1.25)):
            after = alpha*signed + y*error
            b2 = min(1, alpha)*b
            old = loss(signed)-loss(signed+y*b*z)
            new = loss(after)-loss(after+y*b2*z)
            assert new + 1e-8 >= old-3*scale**2*abs(alpha-1)-2*abs(error)
            count += 1
    return count


def relative():
    rng = Random(88741)
    n = 0
    for outer in (1, 5, 100):
        for inner in (1, outer, 2*outer):
            budget = F(inner**2, 100)
            for value in (-10**6, -1, 0, 1, 10**12):
                base = F(value)
                a = base
                theta = F(1)
                paid = F(0)
                for _ in range(32):
                    alpha = 1+rng.randint(-1, 1)*budget/(64*outer**2)
                    e = rng.randint(-1, 1)*budget/64
                    paid += outer**2*abs(alpha-1)+abs(e)
                    theta *= alpha
                    a = alpha*a+e
                    assert paid <= budget
                    assert F(9, 10) <= theta <= F(11, 10)
                    assert abs(a-theta*base) <= 2*paid
                    assert abs(base) <= F(10, 9)*(abs(a)+2*paid)
                    for rho in (F(1, 2), F(1, 8)):
                        z = 4*abs(base)/inner+rho*inner
                        assert inner*z/2-abs(a) >= F(9, 10)*abs(base)+rho*inner**2/2-2*paid
                    n += 1
    return n


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("one-sided gain checks", envelope())
    print("exact offset prefixes", relative())
