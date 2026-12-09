# 166. Both ordinary high slopes lost, with J17 pivot still nonzero

Assume W,D nonzero, original t17 slope zero as a function
and its J coefficient nonzero. Reconstruct J. If the
original s23 slope is identically zero, both coefficients
of the affine-in-s row 23 vanish. They are both affine in q.

If either q slope is nonzero, reconstruct q from that
coefficient. The other coefficient and t17 intercept give
two coprime equations in b,r after guard saturation. Hence
b,r,q,J are algebraic constants on any curve. A nonconstant
τ requires varying s. If the constant term n0 of the
completed frozen numerator is nonzero, τ=(n0+n1*s)/(d*s²)
has degree 2 over the field of these constants in s;
any extension to the actual source curve still has even
degree over QQ(τ). Thus an odd curve needs n0=0 and
both coefficients in s of row19 zero.

The univariate gcd of the b-resultants imposing these
extra constraints has only 4r³−3r²+2r−1 in its support
for either q pivot. Over that cubic field the exact
joint b-gcd is quadratic and divides the reconstructed
product of W,D and the chosen inverses. No open curve.

If both q slopes vanish, all four b,r coefficients from
row23 must vanish. The two plane coordinates are again
algebraic (exact common polynomial gcd 1), with only
the same r cubic in resultant support. The exact b-gcd
there is linear and divides the reconstructed guard,
excluding this last q-inverse loss as well.
