"""Rational endpoints and the rowwise average for the 50/57 cover."""

from fractions import Fraction as Q
from math import comb

if not __debug__:
    raise RuntimeError("enable assertions")

N, D, C = 50, Q(68, 5), 57
even = list(range(1, 14))
odd = list(range(3, 14))
assert set([32 - 2 * m for m in even] + [29 - 2 * m for m in odd]) == set(
    range(3, 31)
) - {4, 25, 27, 29}
assert sum(even) == 91 and sum(odd) == 88 and len(odd) == 11
assert sum(2 * m for m in even) + sum(2 * m + 3 for m in odd) == 391
assert D**3 > N**2
for i in range(1, 12):
    assert comb(13, i) - 13 * comb(12, i) == -(12 - i) * comb(13, i)
    assert comb(14, i) - 14 * comb(13, i) + 91 * comb(12, i) == comb(14, i) * comb(
        13 - i, 2
    )
I = Q(1, 2)
for j in odd:
    S = sum(range(3, j + 1))
    lo = j * (j + 1) - S - 3
    hi = (j + 1) * (j + 1) - S - 3
    assert lo == j * (j + 1) // 2 and hi == (j + 1) * (j + 2) // 2
    I -= Q(3, j + 1) * (Q(1, lo) - (Q(1, hi) if j < 13 else 0))
assert I == Q(876869381, 2164322160)
J = I - Q(3, 182 * 14) - Q(179, 182) * Q(3, 406)
loss = J * Q(C**3, 9 * N**3) / D**3
assert loss == Q(170783434253371, 6578477405660160000)
assert loss < Q(26, 1000000)
assert loss < Q(25961, 10**9)
print("rowwise moment", J)
print("uncovered <=", loss)
print("covered percentage >=", float(100 - 100 * loss))
print("PASS")
