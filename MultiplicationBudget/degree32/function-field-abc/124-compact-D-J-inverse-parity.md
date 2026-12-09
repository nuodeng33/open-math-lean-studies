# 124. Finish integral compact D=0 in the ordinary source chart

At loss of the J pivot, both d1=d0=0 are necessary. Their exact
b-resultant has r-degree 119 and irreducible support degrees
1,3,6,8,19,61. Degrees 6,8 cannot contribute odd weighted pole
degree. Over the residue number fields of odd degrees, good-place
kernel upper bounds for the b-gcd are 1,2,1,1 respectively.
Exact verified common divisors of each of these degrees show
that the first three divide W, excluding every b in those cases.
The degree-61 r factor has a single possible b, reconstructed
and checked exactly. Here W may be a unit, so the unsolved
variables J and q must actually be considered.

At that exact b/r center, the coefficient of J^2 in s0 vanishes
in Q(r); hence its bidegree in (J,q) is at most (1,1).
The high row 19 has bidegree at most (2,2). The resultant of
s0 and row19 eliminating q has J-degree at most 4. After good
reduction at the simple linear r-place p=65537,r=49736, the
center is b=52812, W is nonzero, and that resultant has the full
degree 4. It can therefore be made monic over the number field
DVR at this place. All four q degrees are verified to be
unchanged under reduction, so each of the six pair q-resultants
reduces to the correctly specialized resultant. Their reductions
have common monic J-gcd J²+51044 J+12512. Its discriminant
16453 is nonsquare in the residue field.

Any actual finite J value at a solution satisfies all six
resultants. Its monic minimal polynomial over Q(r) has integral
coefficients at this place, because it divides the monic
integral degree-4 resultant and the DVR is integrally closed.
Its degree does not drop upon reduction: it is monic, and
the division of every integral resultant by it also remains
integral. So its reduction is a positive-degree divisor of
the irreducible quadratic common gcd and its degree is two.
Thus the original residue field has an even-degree subextension
over Q. This disposes of the last possible odd J-loss case.
No existence of an actual lift has been asserted.

Together with 120--123, every integral compact D=0 center with
W a unit in the ordinary t/s projection is even or excluded,
including both reconstruction losses. Together with 116 this
handles both W and D loss under those hypotheses. Full compact
parity still requires original coordinate-pole/unbounded and
other charts. Verification is exact algebra, not Lean.
