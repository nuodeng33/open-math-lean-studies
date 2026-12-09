# 251. The regular critical residue is constrained to a degree-27 field

Keep the 246 bounded active p0/r-unit setup. At e=2/3 on
the regular feedback stratum bDq(12q²−r)≠0, let X=b²/r³
and Y=bq/r², intrinsic original residues. The necessary
residue equations force X to satisfy a primitive degree-27
polynomial irreducible modulo 619. Thus the original
residue degree is a multiple of 27, not necessarily even.
No lift or existence is asserted; this does not close
the parity of the stratum. Y is already rational in X
in this necessary system.

Use the exact mixed-weight readouts of 250. In the seven
rows R3,R5,R7,R11,H17,H19,H23 there are four linear
correction columns M and two source columns C,F, the cubic
and frozen sources. The actual sources are a combination
of C,F with nonzero coefficients U,−3Δ₀/2. Consequently
the seven-by-six matrix [M C F] has rank at most five:
all seven maximal minors vanish. This removes the source
ratio without assuming any particular four-row submatrix
invertible. In particular the extra pivot that occurs if
one uses only the cross products of three fixed-row
augmented minors is not inverted.

After eliminating the early even pair and t, the replay
verifies the simultaneous homogeneous reduction
r=s²,b=s³B,q=sQ, with correction scalings
a²/s, a², a²s, a³ respectively. Row factors are units
on this stratum; the frozen column has the same additional
factor s/a³ in every row. The rank condition can therefore
be calculated at a=r=1 in B,Q, over an auxiliary scale
if necessary. In each maximal minor substitute Q=Y/B,
clear denominators and verify uniform parity of the B
powers, so that after removing a possible unit B factor
the polynomial uses only X=B² and Y. These are the original
intrinsic residues defined above; the scaling contributes
no degree to the result.

Take the exact rational Gröbner basis with the genuine
guard X Y (4X+3)(12Y²−X) inverted by a variable w. The
reduced basis has leading monomials w,Y,X²⁷ in lexicographic
order w>Y>X, and its last polynomial is univariate in X.
In particular the degree-27 polynomial and linear formula
for Y are necessary also at points where a chosen pivot
could vanish. The replay preserves the primitive coefficients
and checks degree and irreducibility of the reduction
modulo 619. The generic frozen field is purely
transcendental over Q, so the same polynomial is irreducible
there. By the tower law the residue degree is divisible
by 27. This certificate distinguishes a remaining
odd-degree candidate from the even-degree conclusion
of the strict low-e calculation, without claiming that
the candidate extends to an original place.
