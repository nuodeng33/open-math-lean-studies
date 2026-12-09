# 131. Finish the entire ordinary q-only source chart

Continue 127 on the projected (6,11) curve. At any center
where the linear J recovery has nonzero denominator, the
h coefficient of homogenized s0 is a unit, and the high
normal rank is at least two, 127 gives an exact excluded
guard surface. The remaining supports project finitely to r:

* The b-resultant for the J recovery denominator has exact
  r-degree 208 and irreducible degrees 2,36,42,84.
* The b-resultant for the recovered homogenized s0 intercept
  pivot has exact r-degree 514 and irreducible degrees
  2,26,36,42,84.
* Take one of the nine reconstructed 2×2 normal minors.
  Its exact b-resultant has degree 983 and factor degrees
  1,2,14,26,36,42,54,84,116. True rank loss requires all
  minors to vanish, hence divides their joint norm support.
  The good-prime divisibility test at 65537 and 65539,
  retaining factors whose full-degree reduction divides
  the resultant gcd, certifies the necessary characteristic-zero
  support degrees 2,36,42,84.

No auxiliary normalization parameter is being counted here:
all retained r degrees are degrees of the actual r coordinate
over Q. They are even and hence irrelevant to odd weighted
pole degree regardless of lift or ramification order. This
covers the finite rank and inverse exceptions on (6,11).

Together with 129 (W) and 130 (off both curves), the entire
q-only boundary, with b,r,J integral in this original ordinary
projection, contributes no odd pole degree. This does not
claim no poles at all, nor does it cover J-only, remaining
b-only, simultaneous coordinate poles, other source strata,
or overall parity. Exact computational algebra, not Lean.
