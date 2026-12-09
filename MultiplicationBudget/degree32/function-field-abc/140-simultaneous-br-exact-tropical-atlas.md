# 140. Exact finite atlas for simultaneous b,r source poles

Use the original (b,r,J,q) chart, with v(b),v(r)<0;
this atlas assumes J and q are nonzero as rational functions,
not that they are units. The coefficient valuations in Q
are zero. The maximum support pairing computes the negative
valuation unless the corresponding initial form cancels.
For each fixed J and q power keep only the b/r upper-face
terms occurring for a positive pole ratio. This pruning is
valid for all signs of the other two coordinate valuations.

Construct the Minkowski sum of the seven Newton polytopes
of H19,H18,H15,W,P,Q,s0. Its normal fan refines all their
leading forms simultaneously. Enumerate the 65 facets
and 174 vertices, 904 proper faces. The external floating
hull is used only to propose data: every support inequality
is verified by exact integer dot products on the original
supports; exact sparse linear identities certify boundedness;
all full-rank four-facet intersections are exhaustively
checked using bounded exact integer determinants and the
feasible vertices are precisely the enumerated vertices.
The latter are actual Minkowski sums by construction.
The s0-only hull has a separate same-style exact certificate.
For that hull the Newton support W+P+Q satisfies every
half-space of 2 times the s0 hull except the (4,2,-3,0)
facet inequality, with exact excess 2 there. This fact
alone does not exclude nearby weight directions.

Only 181 atlas cells with positive b/r pole weights have
at least two monomials in all three high leading forms.
Of these, 46 have a monomial s0 initial form and a
nonpositive bound for naive tau pole growth on every
normal cone ray, so they cannot give a pole. On the
remaining 135, include s0's initial equation only if
the naive upper pole bound is nonpositive on every ray
(and cancellation of s0 is therefore necessary for a pole).
Use the saturated integer kernel of the cone's normal
matrix to rewrite all exponent differences as characters
in the original residue field. This avoids dividing by
any unverified auxiliary root. Exact rational gcds and
torus Gröbner bases give 37 more no-root cells. Of the
98 still to check, 97 have compatible initial constraints,
and one hit the Gröbner time cap. No initial compatibility
is called a lift or a source point. The data merely organize
the remaining residue/valuation/guard proofs.

This atlas covers the br subset of simultaneous poles.
Cases outside that subset or with an identically zero
coordinate need an adapted support calculation. Neither
global parity nor d(6) is claimed.
