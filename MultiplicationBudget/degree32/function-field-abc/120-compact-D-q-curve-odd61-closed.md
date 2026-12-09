# 120. Entire H q-pivot-loss curve cannot contribute odd weighted pole degree

On the W-unit, J-pivot-unit H=(8,17) curve of 118, the exact
projection of 119 reduces possible odd contributions to one
irreducible r factor P of degree 61. Over K=Q[r]/(P) write
F=H(b,r), G=W(b,r)d1(b,r), and T for the first saturated
q-resultant (rows 19/18). Every allowed center must satisfy
F=T=0 and G!=0.

At p=65537 and a residue place cut out by the degree-58
simple factor of P mod p, F retains degree eight in b and
the gcd of F,T in the residue field has degree one. To see
why this is a rigorous upper bound in characteristic zero,
make F monic using its leading coefficient, a unit at the
chosen place. Then K[b]/(F) has a free monomial model over
the localization at the place. Multiplication by T is a
matrix over that local ring, and a nonzero minor after
reduction lifts to a nonzero minor in K. Its nullity over
K is therefore at most the residue nullity, one. Over a
field the nullity is exactly the degree of gcd(F,T), as is
seen by writing both polynomials as multiples of their gcd.

A b in K was reconstructed with good-prime CRT only as a
candidate. The verifier checks the three identities F(b)=
G(b)=T(b)=0 exactly over Q[r]/(P); it also checks the above
good-place bound. Hence this is the only possible b above
this degree-61 r point, and it is excluded by the guard.
Together with the even residue-degree cases in 119, this
closes the entire H subcase for odd weighted pole degree,
without assuming that any of the other centers lifts.

This does not cover the non-H q inverse points, the actual
J inverse loss, the ordinary D rank-drop centers, the
remaining ordinary residual intersections, or coordinate poles.
All verification is exact computational algebra, not Lean.
