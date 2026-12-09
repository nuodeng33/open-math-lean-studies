# 246. Bounded early-even rigidity without a tilt-order assumption

On the integral q,t, active p0/r-unit support of 205,
let 0<e<2 and the odd slots be of order at least three,
with J0 a normalized unit. Then
`r U=8J0, h=3U/8, k=0, u=aU/4, v=lU/8`.
Unlike 245, we do not assume v(R10)>2; that inequality
now follows from the conclusion and the unit tilt.
This fixes the first-layer profile, not its lift
or the parity of the bounded support.

The prefix and the class-three R7 argument of 245
do not use the extra tilt bound. The exact tilt gives
v(R10)≥2 since R9 has order at least three, so its
order-e row vanishes. We can therefore use the same
R6/R10 even rows. Use only R5 at order three to
express h, retaining k as an unknown. Do not use R9
in the elimination. Use the prefix for u and R7 at
order 3+e for v, as in 245. Set L=rU−8J0 and
D=4b²+3r³.

For D=0, the even pair gives a=0, i=−2bl/r and l≠0.
With z=2b/(3r) (a nonzero rational coordinate) R3 and
R11 reduce to 162klz⁴ and 3lz(−L+45kz). Thus k=L=0
without extracting a square root.

For D≠0, solve the even pair; a≠0. If b=0 the
R11 coefficient is −16arL/3, so L=0, and H23
then gives −4ak/3. If b≠0 the R3/R11 linear
determinant in L,k is a unit multiple of
`P(X)=2880X³−2992X²−2676X+2619, X=b²/r³`.
It suffices to consider P(X)=0.

On that locus the coefficient of k in the reduced
R3 is nonzero: after removal of units it is
E(X)=144X²−32X−69, coprime to P. Thus if L=0
we have k=0. Otherwise express Y=bk/(rL) by R3:
`Y=(64X²−4X−39)/(8E(X))`.
Use rational homogeneous coordinates r'=X,
b'=X², q'=bq/r² by scaling r,b,q,k with weights
2,3,1,−1 and scale b/r². The replay checks the
homogeneity of both low equations and both
leading H23,H19 after the odd/even substitutions.
Dividing out the nonzero a,L leaves effectively
one variable q' in H23. Its coefficient is
`30(4X−3)²/(X E(X))`,
nonzero since P is coprime to E and 4X−3.
Substitute the unique q' into H19. Its cleared
numerator has resultant
`−2903486490803092612356765513972449280`
with P, and all its denominators are coprime
to P. Hence the nontrivial L,k case is impossible
also here. All reductions used the original
residue equations, with rational operations only.

The solved R5, prefix and R7 give the claimed
profile. Evaluating pure R9 at order three now
gives zero (check replay), so the unit-tilt
relation yields v(R10)>2. The higher-order
bounded equations and global B parity remain open.
