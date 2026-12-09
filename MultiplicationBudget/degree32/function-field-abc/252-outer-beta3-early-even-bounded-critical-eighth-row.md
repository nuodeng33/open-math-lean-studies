# 252. The eighth original row rules out the degree-27 candidate

The regular bounded critical stratum of 251 is empty:
e=2/3, p=0 at residue, r a unit, active tilt, later odd
slots, and bDq(12q²−r)≠0. The degree-27 condition was
necessary for the first seven readouts but cannot extend
to the original eighth one. Together with 247–250 this
settles local parity on the two bounded feedback strata
of 247. Other no-gap strata and global parity remain open.

Use the exact equivalent residual row
`R=H15−(4d2−Y2)H17−(4d3−Y3)H18`,
with H15 already corrected by tH23 as in 223. Evaluate
its exact polynomial at the full odd baseline of 247,
before setting p=0. The coefficientwise replay checks
that every surviving monomial has critical order at
least five: weights (n0,n1) satisfy 3n0+2n1≥15.
Thus there is no residual term from drift in the actual
quartic below five. At order five the two possible
baseline blocks have weights (3,3),(5,0). At p=0
their sources are, respectively,
`U(60a³q²+7a³t/4+18a²lq)` and `4q³Δ₀`.

For the first derivatives in d3,d7,d11, the order is
at least e; for the derivative in d9 it is at least zero.
The replay verifies these bounds before setting p=0.
This is enough by 247's correction bounds 13/3 and five.
All terms containing two corrections are above five,
since the original R polynomial has integral coefficients
and all the corrections have order at least 13/3. Hence
the additional order-five row uses the same four unknowns
and two source columns as 251, with its linear response
given by the exact first derivatives. The same scaling
as 251 applies; after eliminating t and the even pair,
the cubic row and linear responses have factor a³s²,
and the frozen row has factor s³. The replay checks both.

Append the new normalized row to [M C F] of 251.
On a place, every six-row minor still vanishes. Use
the rows R3,R5,R7,R11,H17 and R. Substitute Q=Y/B
into the cleared minor numerator and descend to X=B²
as in 251, using even or odd B powers with a unit B
removed. Reducing this new polynomial by the exact
previous Gröbner basis leaves a nonzero univariate
remainder of degree 26 in X. It is coprime to the
irreducible degree-27 polynomial of 251, so no common
residue can satisfy both requirements. No smaller
matrix pivot is inverted. This excludes the critical
stratum, rather than counting a hypothetical lift.
