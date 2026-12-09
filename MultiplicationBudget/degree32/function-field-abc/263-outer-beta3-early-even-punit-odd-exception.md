# 263. Bounded p-unit non-rigid places have even residue degree

Keep the active later-odd early-even assumptions of 259, with
p a unit and q,t integral. The prior work covers odd-leading
rigidity up to a possible non-rigid bounded branch. This branch
now contributes only even-degree finite residue places.
Together with 260, throughout the p-unit chart either the
intrinsic residue degree is even or the odd first-layer profile
is the universal one. The latter places still need higher-order
analysis; there is no global parity conclusion.

Work in normalized p=1 coordinates, with r,b here standing for
intrinsic r/p²,b/p³. The bounded non-rigid exceptions from
261–262 outside already-even fields have q≠0, t≠0,
a≠0, l+2a≠0. Let H,K,J,V be the four odd differences. If H=0,
the combination H19+(1−q)H23 gives (2a+l)K=0. Then H23 and H17
give V=J=0, contrary to non-rigidity. Thus H is nonzero.

By 259, if the two even rows lose rank, their sextic locus is
even and their cubic locus is either rigid or even. Therefore
assume rank two. Its unique projective even kernel is the cross
product (A,L,I) of the two rows. Rescaling the even vector by a
nonzero scalar does not change the kernel of the mixed low system:
R5 has no even coefficient; R3,R7,R11 are homogeneous in the
vector once V is rescaled by the same scalar. Equivalently, use
a=A,l=L,i=I and the correspondingly rescaled V. Then A≠0.
Let N be the four-by-four homogeneous low matrix at this vector.
It must have determinant zero. Its primitive polynomial F has
total degree 16.

Let P be the minor of N in the first three rows (R5,R3,R7)
and the columns K,J,V. If P=0, the b-resultant of F and P
projects r onto irreducible factors of degrees 3,6,40,48
(with multiplicities 2,2,1,1). The cubic is exactly the P3 of
259. At that cubic the original pair of equations forces
(b−b0)^2=0, where b0=−r²/2+2r−5/6. Thus b=b0 and the cross
product vanishes, contradicting rank two. All other degrees
are even.

If P≠0, normalize H=P. Cramer's rule fixes K,J,V from the
first three mixed low rows. The original affine high H23 then
fixes q:
q=((18A−3L)H−3AK+V)/(40AH).
Writing this in lowest terms over Q[b,r], its denominator is a
divisor of 40AH up to a rational scalar; hence nonzero here.
Substituting q in the original high H19 and clearing its
denominator gives polynomial Q of total degree 30. The
b-resultant of F and Q has irreducible degrees 3,6,48,134 with
multiplicities 8,8,2,1. The only odd one is again P3, and the
rational ideal (F,Q,P3) implies (b−b0)^2=0. This again
contradicts rank two. The other factors all yield even residue
degree via the original element r/p² and the tower law.

The replay regenerates all matrices from the circuit,
factorizes both projections over Q, and checks the two cubic
ideals exactly. No parity is assigned to auxiliary roots used
in putting p=1. The result deliberately leaves the universal
first-layer profile and its higher-order lift unresolved.
