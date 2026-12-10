"""Uniform sign-pattern separation between the four- and five-line caps."""

from fractions import Fraction as Q
from functools import cache
from math import isqrt

from verify_four_line_cap import upper_bound


@cache
def acute_pair_lower(correlation):
    """Bound the two-row cost when their normalized positive entry is >= correlation."""
    left = correlation/8
    gain = max(Q(1,3) + upper_bound(8*correlation), 2*upper_bound(correlation))
    knots = [left + (correlation-left)*Q(i,64) for i in range(65)]
    for lo, hi in zip(knots, knots[1:]):
        gain = max(gain, upper_bound(lo) + upper_bound(correlation**2/hi))
    return Q(2,3) - gain


def sqrt_lower(x):
    scale = 10000
    return Q(isqrt(x.numerator*scale**2//x.denominator),scale)


def check_three_positive_lower_bound():
    # Bounds on cos(pi/5), cos(2*pi/5) and sin(2*pi/5).
    h_upper, d_upper = Q(8091,10000), Q(3091,10000)
    assert (4*h_upper-1)**2 > 5 and (4*d_upper+1)**2 > 5
    assert 1-h_upper**2 > Q(587,1000)**2
    assert d_upper < Q(31,100) and 1-d_upper**2 > Q(951,1000)**2
    lo, hi = Q(587,1000), Q(81,100)
    knots = [lo + (hi-lo)*Q(i,8) for i in range(9)]
    for a, b in zip(knots, knots[1:]):
        other = -Q(31,100)*b + Q(951,1000)*sqrt_lower(1-b*b)
        assert other > 0
        assert acute_pair_lower(a) + acute_pair_lower(other) > Q(21,100)


def check_one_positive_witness():
    a, t = Q(3,2), Q(7,20)
    own = Q(2,3) - 4*a*(1-t)**2*(t+2)/6 + 2*a*a*(1-t)**3/3
    lo, hi = Q(707,1000), Q(81,100)
    assert lo**2 < Q(1,2) and (4*hi-1)**2 > 5
    # The weak diagonal into either long column is clipped identically.
    assert (2*hi*hi-1)**2/a < t*t
    knots = [Q(707+i,1000) for i in range(104)]
    for x, y in zip(knots, knots[1:]):
        acute = 3*x - 4*x**3
        weak = max(Q(0),2*y*y-1)
        assert acute > 0
        witness = own + 2*a*a*max(Q(0),acute-t)**3/(3*acute) + weak**2
        assert witness < Q(19,100)


if __name__ == "__main__":
    check_three_positive_lower_bound()
    check_one_positive_witness()
    print("four-line interval: uniform one- versus three-positive comparison passed")
