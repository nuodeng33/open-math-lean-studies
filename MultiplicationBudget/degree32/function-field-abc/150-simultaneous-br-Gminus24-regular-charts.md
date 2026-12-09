# 150. Close cells 2 and 56 in the regular Z chart

Use the exact torus equations of the original saturated lattice
and the small-row Gröbner certificates saved in 148. Cell 2 gives
G=bJ=-1/24 and q/r=1/9 in residue with Z=b³/r⁴ of positive order.
Cell 56 gives G=-1/24 and q(4b³+27r⁴)/r⁵=3 by combining its two
basis equations. All the cell-56 invariants have order zero; hence
Z is a unit, and 4Z+27 must also be a unit by that last relation
and q/r being a unit. Write V=q(4Z+27)/r; its residue is 3 in both
cells. With h=r/b of positive order the original coordinates are
r=1/(h³Z), b=1/(h⁴Z), J=G h⁴Z, q=V/(h³Z(4Z+27)).

Substitute, clear the powers of 4Z+27, and strip common Laurent
monomials in h,Z separately from each polynomial. The resulting
polynomials are regular even at Z=0. On h=0, G=-1/24,V=3, the high
19,18 equations vanish identically in Z; their Jacobian in G,V
is a nonzero rational times 4Z+27. Let S,T be the normalized
exact s0 and guard. Cancel their h=0 specializations by the
cofactor quotient construction of 148 and divide by h to give E.
The multiplier of T on the axis G=-1/24,V=3 is a nonzero rational
constant. S,E vanish along that axis and their Jacobian in G,V
is also a nonzero rational times 4Z+27. All assertions are exact
polynomial checks; scripts retain the pole chart output only
for exploration and do not apply this proof to it.

Thus over R=QQ[Z,(4Z+27)^(-1)] the pair S,E has a unique formal
G,V graph in h, and it has S=T=0 by the multiplier unit. The
normalized original q slope a has zero constant term there.
Its first h derivative is the script's exact nonzero numerator
proportional to (4Z+27)^2 divided by the S,E normal determinant;
it is a unit in R. Consequently a is not zero as a function on
the graph. The old exact cleared identities
a^(d_i) H_i=A_i*s0+B_i*T imply the graph solves all high equations
over R[[h]] after clearing Laurent monomials. This uses an exact
identity, not an inference from the first jet. Formal uniqueness
for 19 and 18 identifies every actual branch at either center
with the guard graph by evaluating Z in its original completed
valuation ring. This is impossible on the genuine chart, where
s0 is nonzero as a function.

Four old simultaneous b,r pole cells remain: 32,42,84,134.
This is not the complete simultaneous-divergence atlas.
