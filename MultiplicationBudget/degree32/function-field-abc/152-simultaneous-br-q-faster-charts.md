# 152. Close cells 32 and 84: q diverges faster

The exact intrinsic leading equations of 148 give the
following rational centers and positive coordinates.

- Cell 32: X=bJ=-1/24, Y=b³/r⁴=-27/4 in residue;
  h=r/b and k=r/q have positive order. Substitute
  b=1/(h⁴Y), r=1/(h³Y), J=X h⁴Y, q=1/(h³Y k).
- Cell 84: X=b²J=-153/512, Y=r/b=4/3 in residue;
  h=1/b and k=b/q have positive order. Substitute
  b=1/h, r=Y/h, J=Xh², q=1/(hk).

After exact Laurent monomial normalization the H19,H18
Jacobian in X,Y is invertible in both charts. Write S,T
for normalized s0 and old guard, A for the normalized
original q slope. In both charts direct coefficient
comparison gives S=A+kB exactly. Cell 84 has an invertible
S,T Jacobian and B nonzero at the center, so the unique
S,T graph has A=-k times a formal unit, nonzero at actual k.

For cell 32 cancel the h=0 specializations of S,T and
divide by h, obtaining E; its cofactor of T is a unit
and the S,E Jacobian is invertible. Exact substitution
shows S=E=B=0 on the h=0 axis with X=-1/24,
Y=(3k-27)/4 identically in k. Thus B on the guard graph
is divisible by h. Its h derivative at the center is
nonzero by the certified first derivative calculation.
Therefore B=h times a formal unit, and A=-kh times
a formal unit on the graph.

In each case A is nonzero after evaluating h,k in the
actual valuation completion. The original cleared
guard identities imply all high equations on this graph;
H19,H18 uniqueness identifies all genuine candidates
with it, contradicting the generic condition s0 nonzero.
The evidence is exact symbolic arithmetic, not Lean.

Only original b,r simultaneous pole cell 134 remains.
Other simultaneous divergence patterns are still open.
