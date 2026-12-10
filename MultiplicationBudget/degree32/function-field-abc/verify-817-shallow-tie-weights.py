#!/usr/bin/env python3
from fractions import Fraction as Q

def require(gap, allow_left=False):
    lo, hi = map(gap, (Q(6, 7), Q(6, 5)))
    if lo < 0 or (lo == 0 and not allow_left) or hi < 0 or max(lo, hi) == 0:
        raise ArithmeticError((lo, hi))

# Every gap here is affine; the right endpoint is not included.
m = lambda e: (6-e)/3
l = lambda e: 2*e
f = lambda e: 2-e
T = lambda e: 4+2*e
d = lambda e: 2*m(e)-l(e)
for g in [
    lambda e: 8-m(e)-T(e), lambda e: 3*m(e)-4*e,
    lambda e: m(e)-e-Q(2,5), lambda e: m(e)-3*e+2,
    lambda e: m(e)+e-2, lambda e: d(e)-f(e),
    lambda e: 3*m(e)+2*f(e)-T(e),
    lambda e: 5*m(e)-l(e)+f(e)-T(e),
    lambda e: 4*m(e)-T(e), lambda e: m(e)+6-e-T(e),
    lambda e: 12-2*m(e)-T(e), lambda e: 2*l(e)+f(e)+m(e)-T(e),
    lambda e: l(e)+2*m(e)+f(e)-T(e), lambda e: 2*l(e)+d(e)+f(e)-T(e),
    lambda e: 4+l(e)+f(e)-T(e), lambda e: 8-T(e),
    lambda e: 6+e-3*m(e),
]:
    require(g)
print('MF817_SHALLOW_TIE_AFFINE_GAPS_OK')
