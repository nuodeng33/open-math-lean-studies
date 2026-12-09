# 109. Finish the affine frozen-leading loss

Continue 108 at C=A=B=0, where the frozen polynomial in J0
vanishes identically. Even residue degree already follows on the
irreducible degree-six r support. For the three remaining r
supports of degrees 3,13,55, reconstruct the exact monic joint
b-gcd of C,A,B by CRT, verifying exact division and a degree-
preserving modular upper bound. Their b-degrees are 2,1,1
respectively. The degree-three and degree-13 b-gcds are entirely
on the W=0 guard, by exact reduction of a sufficient power of W.

At r55 the b-gcd is linear and W is not identically zero, so this
cannot be discarded by a projected guard. Specialize the original
high19, high18 and high15 equations after clearing the retained
t17 and q23 pivots, taking their exact J0 coefficients in the
degree-55 number field. Their effective degrees are 4,8,9.
Choose the degree-37 factor of r55 reduced at prime 65537 (good:
denominators and all three J0 leading coefficients are units and
the residue degrees are preserved in J0). The joint J0 gcd is 1
in that finite field. Therefore the characteristic-zero joint gcd
is 1: the fixed-degree coefficient rank cannot increase on passing
to the residue field, or equivalently a common root of polynomials
with unit leading coefficients would specialize, after passing
to a prime above this one. This is an exclusion, not merely a
finite field indication. The degree-55 support has no lift in
the required affine chart.

Combined with 108 this settles the entire frozen-leading-
coefficient loss. The later q19 linear-remainder pivot and
source compactification remain outside this certificate.
