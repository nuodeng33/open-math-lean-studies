# 123. The C common curve in the ordinary compact D chart is closed for odd contributions

Use exactly the W,d1,q1 nonzero ordinary chart of 117. Its
three high rows are locally in (s0,C0) with independent
coefficients whenever their b,J,q Jacobian has rank at least
two. At any such center the generic high locus cannot lift
(the local high equations force s0 to vanish identically).
For possible odd pole contributions it therefore suffices
to check the rank-less-than-two points on C.

The exact reconstructed row-18 J-derivative is zero mod C.
Rank drop thus implies either both b,q derivatives of row18
vanish, or both J derivatives of rows 19 and 15 vanish.
Form the four derivative polynomials after reconstruction,
removing factors that are units by the guard before reducing
on C. For each pair, take exact b-resultant of C and one
derivative, and prune via good-prime reduction in the second
resultant as in 121. The residual exact r-factor degrees for
the row18 pair are 3,6,8,60,61,282, and for the row19/15 pair
are 1,3,6,8,35,60,61,84. Even r-degrees contribute only even
weighted pole degree, whether or not genuine lifts exist.

For row18, degree 3 and 61 give gcd bounds of 2 and 2 in b,
then exact verified gcds of those degrees dividing the guard.
For row19/15, degree 1 has exact rank bound zero; degree 3
and 61 give exact gcds of degree 2 which divide the guard.
Degree 35 gives exact verified gcd of degree one. In its
one-dimensional b quotient over Q(r), the common-minor
kernel of the full reconstructed b,J,q Jacobian has zero
dimension by good reduction at p=65537, degree-18 place of
the r polynomial. Here the candidate b divisor is monic;
normalization and coefficient reduction are defined at
that place. If all minors vanished in characteristic zero,
all would vanish after reduction. This proves rank at
least two at the only candidate above the degree-35 r point.

Thus the C chart contributes no odd degree. Combined with
121 and 122, the full integral compact D=0 chart with W,d1
units is accounted for even when q reconstruction fails.
True J-pivot loss (d1=d0=0), coordinate-pole/unbounded
strata and overall B parity remain open. Exact algebra,
not Lean.
