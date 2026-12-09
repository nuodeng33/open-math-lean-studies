# 134. Close the b-only chart with integral scaled coordinates U=bJ and V=bq

Take h=1/b, U=bJ and V=bq, and suppose r,U,V are integral.
This includes k=l=1 and all the nonunit cases k>=1,l>=1.
Use the weighted polynomials after h homogenization; their
W,P,Q,s0 weight degrees are 2,4,4,5. Thus if the leading
s0 is nonzero at the center there is no pole. Otherwise its
leading coefficient and all three high leading terms vanish.
Each is linear in V. The three pair eliminants with s0
have a common projected curve C of r/U bidegree (5,2).

On C, exact V recovery using the leading s0 slope computes
a vanishing homogenized C0 guard. Full elimination of V
after clearing its unit pivot puts the three homogenized high
rows in (homogenized s0,C0). All eighteen reconstructed
2x2 minors in r,U,V,h are nonzero on the generic curve; at
any center of high rank at least two with unit slope the
exact guard excludes the chart. For inverse loss the exact
r norm degree is 16, with support degrees 1,2,3; for rank loss
the good-place exact support reduction leaves degrees
1,2,2,3,2. Discard the even r degrees. At r=2/3 both
gcd tests leave only U=0. There the full set of original
leading equations has constant gcd in V, even allowing V=0.
At the remaining cubic r factor (36r³−54r²+r+11), both
exact gcds are the same monic quadratic in U, irreducible
at a degree-preserving good place over p=65539. Thus the
actual original residue field contains an even-degree
extension (U=bJ is in the original field).

Off C the exact residual projected r supports have only
one odd factor, r=2/3, and the three residual equations
have constant gcd in U there. This eliminates the odd
off-curve case. The entire integral scaled chart cannot
contribute odd pole degree, regardless of lift.

Combined with 133, the still-open finite-rate b-only cases
are (k<1,l>1) and (k>1,0<=l<1), both with residue r=2/3.
The first or second also stands for its zero-variable limit
when the leading scalar equations apply, but any exactly
zero J or q cases must be audited separately as needed.
Simultaneous original coordinate poles and global parity
remain open. Exact algebra, not Lean.
