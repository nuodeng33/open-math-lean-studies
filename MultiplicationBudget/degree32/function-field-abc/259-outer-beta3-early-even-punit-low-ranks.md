# 259. Intrinsic low-rank fields on the p-unit early-even support

Keep the active, later-odd, early-even chart of 205,
with 0<e<2, and now let p be a unit. All statements
below come from q,t-independent original low rows,
so there is no restriction on their pole rates.
For calculations put p=1 by a scale if needed.
The resulting r,b are the intrinsic ratios r/p²,b/p³
in the original residue field. Rank statements are
unchanged by this auxiliary scaling.

## The class-three bound holds without a guard

High27 first gives v(d5)≥3+e. For d9 below that
order its coefficient vector in R3−c3R8,R7,R11 is
the original monic remainder of −x³Q0 in the three
indicated positions, with Q0 the quotient of x³² by
x¹²+x⁸+rx⁴+b. There is no other source at such an
order: the mixed class-one/even terms require their
full 3+e weight and the frozen mixed terms begin at
five. The d9 coefficient in R11 is 2(b−3r+2).
At its zero, substitute b=3r−2 into the other two
coefficients; their resultant in r is −1344.
Thus d9 cannot occur below 3+e anywhere on this support.

## Rank loss of the early even pair

The order-e rows R6−c6R8 and R10 give a 2×3
matrix on (a,l,i). The latter coefficient vanishes
at this order by the exact tilt, not by an assumption
that R10 vanishes at order two. Its rank-drop minors
force the product of the following coprime factors
to vanish for intrinsic r:
`P3=3r³−6r²+9r−4`,
`P6=12r⁶−48r⁵+95r⁴−104r³+78r²−36r+7`.
The replay checks a rational Gröbner reduction,
including the unique rational expression for b
on each factor. Both retain their degrees and are
irreducible modulo 13. Thus all places on P6 have
even degree in the original generic frozen field,
without counting the scale used to put p=1.

On P3 one has b=−r²/2+2r−5/6 and both even rows are
`(−r²−2r+7/3)i=0`, so i=0. Consider the mixed matrix
of original R5−c5R8, R3−c3R8, R7, R11 on h,k,J0,v
after the prefix removes u. Its determinant on the
P3 branch is −28/27 times
A a²+B a l+C l², where
A=732r²−2184r+1076,
B=−1614r²+1764r−474,
C=2421r²−2646r+711.
The norm of C in Q(r)/Q is 32514048, nonzero.
Thus if the determinant vanishes then a≠0, and the
original ratio l/(pa) is a root of the indicated
quadratic in the normalized l/a coordinate. The
discriminant B²−4AC has norm −1299339276189696,
hence is nonsquare in Q(r), and remains nonsquare
after adjoining the independent frozen variables.
So this mixed rank loss on P3 is also even.

Whenever the mixed matrix is invertible the
inhomogeneous system forces the same odd baseline
h=3U/8, k=U/4, J0=rU/8, v=lU/8 in p=1 coordinates.
Indeed its residuals at this profile are zero or
multiples of the two exact early even rows.
On rank two the even vector can be represented by
the row cross product, and the mixed determinant
on it is not identically zero (the replay checks
r=b=0 gives −6496). The mixed-rank locus on that
rank-two chart and lifting of the rigid profile
are not settled here. There is no global parity claim.
