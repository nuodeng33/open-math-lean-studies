# 161. Identically zero coordinates with varying projection

Work over QQ in the chosen specialization. Set each coordinate
b,r,J,q to zero separately. Eliminate J in the b,r,q zero
strata and q in the J zero stratum. The three pairwise exact
resultants are nonzero. On any integral source curve whose
remaining two coordinates have a varying projection, its
height-one prime in the base plane is therefore an irreducible
factor of the gcd of those resultants.

For each such factor F, reduce the high polynomials modulo
F and compute their gcd in the eliminated coordinate over
the fraction field of QQ[base coordinates]/(F). The script
uses pseudo-remainders with a nonzero leading coefficient
in that field, reducing modulo F at each step, so zero
remainders certify divisibility without denominators. In
all factors except one, the gcd divides at least one of
W,D,s0 (in fact s0 in all those factors), so a generic root
cannot belong to a component with the original genuine
guard. For the exception b=0, F=r²−3r+1, the root of F
lies in the function field and thus in the residue field
of every place over QQ, forcing even residue degree.
No base change is used to count parity.

Resultants and reduction concern generically varying base
projection only. If the projection is a point while the
eliminated variable varies, each coefficient of all three
high rows must vanish at that point; that finite coefficient
test is an independent obligation. The reductions here do
not assume pairwise resultants detect a common root in
the converse direction and do not conclude global parity.
