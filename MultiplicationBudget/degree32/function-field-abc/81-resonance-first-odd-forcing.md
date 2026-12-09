# 81. First odd forcing at the next resonance β=3α

Work on the bounded original quartic chart with omitted odd inputs
O(j) and even inputs O(η²), before using an even-coordinate shift.
Let U be the residue of Y29 η³/j; it is now nonzero in the frozen
generic chart. Let A be the residue of ν η R10/j from the tilted ninth
row (=ν·(η³/j)·(R10/η²)). The β<3α argument cannot set either to zero.

The five first odd rows are
  M c + U (rem(X^29,d) - e_5 R8) = A e_9,
where M is the exact 04 matrix, d=X^12+pX^8+rX^4+b, c ends with D1=1
after dividing by j, and the equation uses coefficient projections
11,9,7,5,3. This follows from the original 29th readout replacing
C5/j by U-2h (in normalized variables); the 27th readout still has no
forcing at odd order j, since η⁵=o(j). Nonlinear terms require extra odd
or vanishing even perturbations. Both new inputs act only in class one,
so the rank locus of the complementary homogeneous 3-by-2 block survives.

In the cubic rank-zero locus with p unit, normalize p=1, so
b=-r²/2+2r-5/6. Both (h,k) columns vanish in rows 9 and 5. Their
D1 entries are equal to d3=7/3-2r-r² and their Y29 entries equal
f3=r²/2-2r/3+1/6. Hence the first layer does not contradict the
cubic as 04 did away from resonance: instead it forces A=0 and
the normalized Y29 ratio to be -d3/f3. The weighted original ratio
is Up², the residue of Y29 D8²/D1. Thus an odd candidate here has
vanishing first active-even term R10/η² and a specified invariant
residue, not a lifted branch. At p=r=0, the forced ninth term is
zero, the D1 entry is 2b and hence A=2b≠0. The nonzero A case and
higher relative orders require their own parity analysis.

## Exact leading equations without root-scale normalization
Use weights η²,η³,η⁵ and retain a possibly non-one unit
J0=overline(j/η³) in H=h X⁹+k X⁵+J0 X. Let A,U,F now denote the
raw frozen Y30,Y29,Y27 coefficients for these weights (the U above
was divided by J0). Let E=a X¹⁰+l X⁶+i X², T=u X⁷+v X³.
Compute
  Q1,R1=div_d(U X²⁹-HQ),
  Q2,R2=div_d(A X³⁰-EQ),
  R3=rem_d(F X²⁷-HQ2-EQ1-TQ).
The first even row is R2[6]=(A-2a)R0[8]; the active feedback is
R1[9]=ν R2[10]. The fifth row is R1[5]=(U-2h)R0[8].
The class-three block reads R3[11]=R3[7]=0 and
R3[3]=(6ha-2hA-2aU-2u+F)R0[8].
The true first prefix at this order is
  3u=F-6ah+3hA+3aU-2AU.
The five higher leading rows (including t derivatives) are regenerated
from the original coefficient recursion. On W-unit charts solving
the odd 9/5 system makes h,k affine in J0,U,νρ for ρ=R2[10].
For fixed ρ, these h,k make every low/prefix equation linear in
a,l,i,u,v,F. W-zero and class-three-rank-zero charts require
separate linear systems; no new parity conclusion from these rows yet.

In the p-unit chart take the scale λ with λ⁴=D8. All raw resonant
coordinates then descend to the original place, without adjoining a
new residue root: (h,k,J0)=(D9,D5/D8,D1/D8²),
(a,l,i)=(D10,D6/D8,D2/D8²), (u,v)=(D7,D3/D8),
and (r,b)=(D4/D8²,D0/D8³). Use normalized q=q_original/D8 and
t=C0/D8². These formulae refer to their residues in the indicated
order; the coefficients A,U,F are exactly the frozen coefficients in
this unshifted convention. For unit ρ the Y10 pole is that of D8^5,
which need not be even, so no degree-parity shortcut is justified.
The exact W-unit/new6-unit high projection is saved; the original
numerator constraint num(F)-F_frozen·den=0 must be imposed.
