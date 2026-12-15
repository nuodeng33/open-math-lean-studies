#!/usr/bin/env python3
"""Exact local checks for U05 and U06. Python 3 standard library only."""
from fractions import Fraction as F
from math import factorial


def column_check(cols):
    u = sum(a*a for a, b in cols)
    v = sum(b*b for a, b in cols)
    w = sum(a*b for a, b in cols)
    det = u*v-w*w
    assert det > 0 and w > 0
    den = [u*b*b+v*a*a-2*w*a*b for a, b in cols]
    assert min(den) > 0 and sum(den) == 2*det
    c = sum(F((a*b)**2, d) for (a, b), d in zip(cols, den) if a*b)
    assert c >= F(w*w, 2*det)


def spectral_check(k, r):
    # B' has eigenvalues 1 and r; divide by 1+r^(k+1) after taking degree k+1.
    a, b = F(3, 5), F(4, 5)
    x = a*b*(1-r)
    u, v = a*a+b*b*r**k, b*b+a*a*r**k
    w = a*b*(1-r**k)
    assert (u*v-w*w)*x/w/(1+r**(k+1)) == r**k*(1-r)/(1-r**k)/(1+r**(k+1))


def remainder(alpha):
    A = (1-alpha)*(1-2*alpha)/(1+alpha)
    B = (1-alpha)*(2-alpha)/(alpha*(1+alpha))
    for j in range(1, 20):
        c = A+B*alpha**(2*j)-(1-alpha)**(2*j)
        if j <= 2:
            assert c == 0
        else:
            d = 2*j-4
            assert c == A*(1-(1-alpha)**d)+B*alpha**4*(alpha**d-(1-alpha)**d)
            assert 0 < c < A*d*alpha


def polynomial():
    coeff = [F(j*(2**(2*j-1)-2)-91*(2*j-4), factorial(2*j)) for j in range(2, 7)]
    assert coeff == [F(1, 2), F(-23, 180), F(1, 288), F(167, 302400), F(2887, 119750400)]
    p = sum(c*6**j for j, c in enumerate(coeff))
    dp = sum(c*j*6**(j-1) for j, c in enumerate(coeff) if j)
    assert p == F(39, 4400) and dp == -F(521, 92400)
    assert 4*coeff[2]*p-dp*dp == F(779609, 8537760000) > 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled (no -O)")
    for cols in (((1, 2), (3, 1)), ((1, 0), (0, 3), (3, 4)), ((4, 1), (1, 2), (2, 3))):
        column_check(cols)
    for k in (3, 4, 7, 11):
        for r in map(F, ("1/4", "3/5", "93/94")):
            spectral_check(k, r)
    for alpha in map(F, ("1/100", "1/3", "2/5", "49/100")):
        remainder(alpha)
    polynomial()
    print("PASS: U05 column weights and spectral cancellation; U06 series samples and quartic.")
    print("These are exact algebra checks, not a general proof or a Lean check.")

