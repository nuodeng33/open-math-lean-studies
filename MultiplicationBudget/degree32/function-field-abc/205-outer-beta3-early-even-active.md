# 205. Early class-two inputs with active tilt and later odd inputs

In the original β=3α chart assume the quartic residues p,r,b are
integral and at least one is a unit. Keep the normalized tilt unit
ν of 173 and all normalized odd inputs of order at least three.
Do not impose the usual class-two bound: let the minimum order of
d2,d6,d10 be e∈(0,2), and take their order-e coefficients a,l,i.
These assumptions are separate from 199–204. This note derives
necessary conditions and identifies the exceptional supports.

In the exact low source, R6−c6R8 has class two. Its order-e coefficient
is the homogeneous linearization L6 in a,l,i from the generator of
81 with A=0. Quadratic positive-order corrections are strictly higher;
the frozen class-two coefficients have order at least two. The same
holds for R10 with linearization L10. Since R9 is of order at least
three (all odd terms require an odd input or frozen coefficient)
and e+1<3, the exact tilted row R9=νηR10+O(η^23) forces L10=0.
The argument requires a unit ν; it does not apply on zero feedback.

The raw exact H18, after high27, coefficientwise has order at least
e, and at order e reads
`a(10p³−72p²q+120pq²+6pt−64q³+6qr)
+l(−15p²+36pq−20q²+3t)−2iq`.
This holds term by term: the replay bounds the weights at e=0,2 and
takes the monomials of affine weight identically e on the open interval.
Thus the nonzero vector (a,l,i) is killed by L6,L10 and one of
these high rows:
* integral q,t: the displayed full linear row at their residues;
* q³ strictly dominates t: −64a;
* t strictly dominates q³: 6pa+3l;
* tied poles: −64a+θ(6pa+3l), θ the unit residue of t/q³.
Here rate dominance requires the dominating quantity to have a pole.
This is necessary even when one or both low rows lose rank.

For p=0,r a unit the integral determinant factor is
`16r(48b²q³−20bq²r²+3br²t+36q³r³−3qr⁴)`.
Its leading coefficient under strict q dominance forces
4b²+3r³=0; under strict t dominance it forces b=0.
For tied poles it forces 48b²+36r³+3br²θ=0. These use original
ratios and give no descent conclusion just by adjoining a square
root and normalizing r. For p=r=0 the two low rows reduce to
0 and 2bi, so a new condition beyond i=0 is needed; the determinant
alone is identically zero there. For p a unit the full determinant
is represented by the three explicit coefficient rows in the replay.

Run `./replay-outer-beta3-early-even-active.sh` with Python, SymPy and
python-flint to regenerate the low rows and check the raw degree
and determinant formulas. No claim about earlier odd inputs or
global B-fibre parity follows.
