# 231. Exact low even deformation changes regime at e=2/11

Work under 229's necessary ridge. Denote the exact quartic
parameters by p,r,b, and set a=d2, l=d6, i=d10. Let z be
the residue of 2b/(3r), a nonzero element of the original
residue field. The corrected initial support of 207 gives
res(r)=−3z², res(b)=−9z³/2 and res(i/l)=−3z.
Define the original polynomial
L=12b²p²+12b²r−8bp³r−24bpr²+p⁸−4p⁶r+6p⁴r²+9r⁴.
The previously used leading equation only gives res(L)=0.
The exact low equations sharpen it as follows:
* If 0<e<2/11, v(L)=2e and res(L/l²)=594z⁵.
* If 2/11<e<2/3, v(L)=f−e and
  res(L/(a/l))=−1944z⁹.
* If e=2/11, v(L)≥2e, and
  res(L/l²)=594z⁵−1944z⁹ res(a/l³).
In particular the linear deformation is not the correct
first correction throughout the ridge. These constraints
alone do not exclude any of the three intervals.

Use the exact low sources of 173. Because the active tilt
has unit ν and the odd remainder R9 has order at least 3,
the exact tilted relation implies v(R10)≥2. The sixth
equation is R6−c6 R8=0 with c6=Y2−2a. Let
w=min(f,3e)<2. In these two low even rows through order w,
drop the frozen nonconstant slots (all order ≥2) and all
odd-input effects (even parity requires at least two of
them, all order ≥3). Work with the full exact quartic
divisor D=x¹²+p x⁸+r x⁴+b and class-2 perturbation
E=a x¹⁰+l x⁶+i x².

Monic division of x³² by D+E is polynomial and graded by
deficit mod 4. The class-2 remainder gets only odd degrees
in E. To obtain the coefficient at degree j, recursively
divide −E Q_(j−1) by D, starting with the quartic quotient
Q_0. Degrees ≥5 have order ≥5e>w. The c6 R8 term uses
the degree-zero R8 in the linear part and at the next odd
degree has 2a times a quadratic in E. That latter product
has order at least f+2e>min(f,3e), so does not enter here.

Let L6,L10 be the resulting linear rows, and u6,u10
their i coefficients. The combination u6 L10−u10 L6
has form A a+L l with L displayed above and res(A)=1944z⁹.
For the cubic contribution, specialize only its coefficients
to p=0,r=−3z²,b=−9z³/2, a=0 and i/l=−3z; these are
precisely the leading variables at order e. The recursion
checks that its normalized coefficient in the same row
combination is −594z⁵ at order 3e, when divided by l³.
Thus through order w the original equation is
A a+L l plus this single cubic correction if 3e≤f.
Since f=(2+e)/4, the orders 3e and f cross at 2/11.
Comparing them gives the three stated formulas, including
the possibility of cancellation at equality.

Run the 231 replay to regenerate the linear pivot
polynomial and the specialized cubic. The residues z
and the displayed ratios require no auxiliary root.
The remaining low odd rows and global parity are open.
