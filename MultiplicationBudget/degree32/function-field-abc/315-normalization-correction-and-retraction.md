# Critical correction: the nonzero-slope rational reduction was not equivalent to the original mixed equations

**Retracted as claims about MF-25:** certificates 286, 288, 294, 296, 306, 308 and 312 (and notebook/scout steps descending from the initial reduction 282). The arithmetic in some of these files can be correct for the computed auxiliary system, but the auxiliary system was formed with the wrong normalization. In particular neither the seven S-only centers nor the degree-19 lift obstruction, nor the reported infinity exclusions or corner list, can be used as conclusions for the original regular nonzero-slope chart. Preserve earlier records as a reproducibility trace; do not use their counts as evidence for MF-25.

The low phase rows E6 and E10 determine a projective tuple (A,L,I) by the cross product. The chart a=1 therefore uses l=L/A and i=I/A. In the exact mixed matrix B(a,l,i), the first three columns contain both constant and phase-linear terms; the fourth column is constant. For example, at a=l=i=0 the (first row, first column) entry is 4b+r³−5r+2, not the zero polynomial. Thus B(A,L,I) must not be used as A·B(1,L/A,I/A).

Keep the source scaled by A, and replace the matrix in the rational step by
[
M_{mathrm{correct}}=A B(1,L/A,I/A)=B(A,L,I)+(A-1)B(0,0,0).
]
The first equality must be verified entry by entry over Q(b,r), not inferred from a degree test. The original inhomogeneous low equations, recovered coordinates, and denominator guards must then all be checked before using a resultant, a finite-field certificate, or any boundary argument. The correction changes the affine projections and can change the apparent finite/infinite boundary points themselves.

The direct characteristic-zero zero-q-slope exclusion 281 (d96023f) does not use this rational reduction and is not retracted. This does not modify the independent A010048 project or any other Dot's branch.
