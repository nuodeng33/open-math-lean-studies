# 108. Affine frozen leading loss: the ordinary linear case is guard-zero

Scope is s=f=0 on the p=1 affine chart, with t17 and q23 pivots
retained (their losses were treated in 106–107). Let the reduced
frozen equation be T=C(b,r) J0²+A(b,r) J0+B(b,r), and let G be the
product of certified affine source and t/q projection guards from
the same original chart. We must not solve the quadratic when C=0.

On C=0 with A≠0 we have J0=−B/A. Exact polynomial arithmetic
gives A^(deg_J0 G) G(b,r,−B/A)=0 in Q[b,r]/(C).
The replay evaluates the homogeneous expression by Horner
updates with coefficient reduction modulo C; the terminal
polynomial is literally zero. Since A is a unit at the point,
this contradicts G≠0. There is no odd point in the ordinary
linear case because there is no source point at all.

When A=0, we must also have B=0. The gcd of the b-resultants of
C with A and B has irreducible r-degrees 13,55,6,3. The degree-six
support is even; the other three require actual reconstruction.
Do not infer parity from the elimination multiplicities.
This note does not cover the later q19 linear-remainder loss
or nonintegral source points.
