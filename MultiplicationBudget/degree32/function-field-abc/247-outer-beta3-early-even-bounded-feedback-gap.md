# 247. Feedback raises the odd correction orders on the bounded chart

Keep the 246 hypotheses and write r,b,q,t,a,l,i for the
leading coefficients in the bounded early-even p0/r-unit
chart. In this note D=4b²+3r³ is a residue polynomial,
not the affine H19 correction. Put
`s=min(v(m),v(K7),v(J))`, where m=8d3−3Y3,
K7=d7−pY3/4 and J=8d11−d8Y3, and put
K9=d9−d6Y3/8. Then
`s≥min(3+2e,5−e), v(K9)≥min(3+3e,5)`
on each of the following subcharts:

- b is a unit, q≠0, and 12q²≠r, including D=0;
- b=q=0 and t≠0.

On the additional subchart D=0, q≠0, 12q²=r,
the finite residue degree is even over the rational
generic frozen field. No general evenness for the
other subcharts, or global B parity, is claimed.

## Exact corrections

Section 246 gives s>3 and v(K9)>3+e. Use the exact
quartic divisor, with its higher terms still present.
The exact baseline has odd polynomial
Y3(3x⁹+2px⁵+d8 x)/8 and mixed odd polynomial
Y3(2d2 x⁷+d6 x³)/8. By monic division, it cancels
R5−c5 R8 at even degree zero, and cancels R11,
R7−Y3 R10/4, and R3−c3 R8−Y3(R6−c6 R8)/8
at first even degree, using c3 baseline −d2 Y3/4.
All these baseline identities are checked before
taking p=0 at residue. Multiplication by higher
pieces of the quartic therefore does not create
spurious forcing in the removed orders.

If s<min(3+2e,5−e), then s+e<min(3+3e,5).
The tilted relation gives v(Y3 R10)≥5. Hence the
combined R7 equation forces v(K9)≥s+e before the
other comparisons: below s+e only the constant
quartic coefficient of K9, with nonzero residue
−3r², could be present after baseline removal.
There is no contribution from the high27 error below
s+e, since d5−d2Y3/4=−d2 m/4 modulo terms of order
at least five. Frozen mixed terms are ≥5; the next
baseline forcing in these class-three rows requires
three even factors, so is ≥3+3e. A nonlinear odd
term requires at least three odd factors, of total
order ≥9. A correction in a class-one slot requires
at least one even factor to enter a class-three row.

For weight s in R5−c5R8 and H17, the constant
baseline is above s; for H17 the coefficientwise
bound is min(5,3+2e) with integral q,t, checked in
the original exact polynomial. K9 is above s.
Thus their equations at s are precisely the
linearizations in (h,k,J0) of 245, with unknown
corrections (m/8,K7,J/8). At weight s+e the three
combined class-three equations read their mixed
linearizations in the same unknowns and the first
K9 error, with the high27 error as just described.
The subtractions proportional to R10 and R6 remove
the exact baseline but do not change the mixed
linear coefficients: R10 and R6 have even degree
class, so their linear responses in odd slots vanish
at even degree zero or one. Their nonlinear odd
responses, after multiplication by Y3, are of
order at least nine. Eliminate the K9 error from
R7 using its unit coefficient. These are exactly
L11,L3 of 245 differentiated in h,k,J0, without
requiring a pure R9 equation at the new order.

## Remaining pivots and the exceptional square class

For bD≠0 solve the even pair and use the determinant
of 205 to express t. The two three-by-three minors
using R5, H17 and L11 or L3 are nonzero unit multiples
of q(12q²−r) times respectively 40b⁴+9r⁶ and
−560b⁴+312b²r³+117r⁶ (the multipliers are given
exactly by the replay). The latter polynomials have
no common root since r≠0. At D=0, in the rational
coordinate z=2b/(3r), one has r=−3z². The bounded
H15 gives 3rt=20rq²−4bq. The first minor becomes
27216 l q z⁶(4q²+z²), again a unit under the
stated nonresonance assumptions. If b=q=0 the
same minor is 128 a r⁴ t. In all three cases rank
forces all three weight-s corrections zero,
contrary to the definition of s.

The resulting s bound and the same combined R7
argument give v(K9)≥min(3+3e,5), now retaining
both possible forcing orders. On the exceptional
D=0, 12q²=r with q≠0, the intrinsic residue (2q/z)
instead satisfies (2q/z)²=−1: z=2b/(3r) has the
same weight as q, so their ratio belongs to the
original valued field before reduction. This
forces even residue degree by the tower law,
independently of the correction gap.

Next orders of the regular chart and the other
rank-loss cases are not resolved by this argument.
