# 107. Affine common-zero projection guard q23

Work in the same bounded p=1 active W,D-unit affine source
chart as 106 with s=f=0. Let Q be the high23 q coefficient,
B its intercept, and F the frozen row at s=0. On this pivot
loss Q=B=F=0. We never assume the high17 t coefficient is a
unit, so this also covers simultaneous t17 and q23 loss.

Take the two raw J0 resultants Res(Q,F), Res(Q,B). Their exact
common curve factors have b/r bidegrees (2,5),(8,17). The first
is on W=0. On the second, each pair among Q,F,B supplies a
linear J0 minor by cancelling the quadratic term. Substituting
any of these minor lines with nonzero slope into W D gives zero
identically on the curve. Thus only simultaneous vanishing of
all three slopes matters. Their b-resultants against the curve
have common irreducible degrees 6,8,44 and 61 in r. The first
three are already even. At the last one, exact CRT and
degree-preserving modular rank certify a single linear b-gcd.
The reconstructed b is a rational expression in r; substituting it
in the low determinant D over the exact degree-61 field makes D
identically zero for every J0. Hence no candidate survives there.

Off the two common curves, divide both J0 resultants by their
gcd and take the b-resultant. Its only degrees are 1,28,54.
At r=1/3 the exact b-gcd off the two curves and W guard permits
only b=1/3. The J0-gcd then forces J0=−3/2, but high19 evaluates
to the nonzero constant −334152840060264775680 for every q,t.
Thus the affine q23-lost common-zero locus has no odd original
degree. All assertions are in characteristic zero, including the
determinant guard. The CRT replay uses prime 65537 for the initial
rank bound and validates the reconstructed monic gcd by exact
division. No conclusion here about poles of source coordinates or
the later J0-elimination pivot failures with q23 unit.
