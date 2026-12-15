#!/usr/bin/env python3
"""U04 sections 4-5: exact checks, not a substitute for the proof."""
from fractions import Fraction as F
from math import prod


def check_dd(nodes, weights):
    """Weights proportional to the standard divided-difference weights."""
    m = len(nodes)-1
    assert all(x < y for x, y in zip(nodes, nodes[1:]))
    factors = [w*prod(x-y for y in nodes if x != y)
               for w, x in zip(weights, nodes)]
    assert min(factors) == max(factors) > 0
    for j in range(14):
        c = sum(w*x**j for w, x in zip(weights, nodes))
        assert (c == 0 if j < m else c > 0)


def check(k):
    a = (2*k-1)/(k**2*(k-2))
    b = (k+1)/(k*(k-2))
    assert a*k-1/k == b
    assert b-2*a == (k-1)/k**2
    check_dd([1, 9, (2*k-1)**2, (2*k+1)**2],
             [4-k**2, k**2, -k-2, k-2])
    check_dd([1, (k-1)**2, k**2],
             [b+2, -b*(k-1)**2, (b-2*a)*k**2])
    y, z, prev = k**2, (k+1)**2, None
    for j in range(2, 16):
        den = z**j-(1+2/k)*y**j-1
        num = z**j-y**j-1-2*k
        assert den == z*(z**(j-1)-1)-(z-1)*(y**(j-1)-1) > 0
        assert num == den+2*k*(y**(j-1)-1)
        assert prev is None or num/den < prev
        prev = num/den


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled (no -O)")
    for k in map(F, ("201/100", "5/2", "3", "4", "711/100", "10", "100")):
        check(k)
        print(f"kappa={k}: exact coefficients and divided differences passed")
    print("PASS: local algebra only; not Lean or a proof by sampling.")

