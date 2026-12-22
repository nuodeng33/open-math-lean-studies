"""Rational bounds for the reference tails of SCALED-INDEX-67."""

from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("enable assertions")
for s, k in [(3, 4), (4, 3)]:
    j = 2 * s - 1
    d = F(s - 1, (k - 1) * j)
    e = (F(s, k) + F(1, k * (k - 1) ** 2) + j * d * d) / s
    assert (d, e) == ((F(2, 15), F(13, 45)) if s == 3 else (F(3, 14), F(73, 168)))
    x = F(3, 5)
    u, v, z = d * x * x, d * x**3, e * x**5
    tail = (1 + u + v + z) ** s * (1 + u + v) ** (s - 1) - 1 - j * (u + v) - s * z
    print("weighted annulus", s, k, d, e, tail, "< 3/5")
    assert tail < F(3, 5)
    d /= 4
    e = (F(s, 4 * k) + F(1, 16 * k * (k - 1) ** 2) + j * d * d) / s
    assert (d, e) == ((F(1, 30), F(187, 2880)) if s == 3 else (F(3, 56), F(241, 2688)))
    tail = (1 + 2 * d + e) ** s * (1 + 2 * d) ** (s - 1) - 1 - 2 * j * d - s * e
    print("cube", s, k, d, e, tail, "< 7/10")
    assert tail < F(7, 10)
