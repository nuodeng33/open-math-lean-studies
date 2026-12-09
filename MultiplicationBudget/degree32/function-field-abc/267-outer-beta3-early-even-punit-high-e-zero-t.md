# 267. Bounded zero-t residues at high e are absent

Keep the active later-odd early-even chart, with p a unit,
e>2/3 and an original finite residue place of odd degree.
Both q and t are integral by 265–266; furthermore the zero
residue of q was excluded. We now exclude the entire zero
residue of t. Thus any remaining place on this high-e
support has both q,t of valuation zero.

Normalize p=1 and use the thresholds and fifth-order frozen
source Δ of 265. As before write H,K,J,V for the odd corrections.
Scale by Δ so the frozen source is 1. The original H18
leading equation solves for i, and the next H17 and H23
solve for J and V, respectively, since q is a unit and the
coefficient of V is 2. The order-five additive terms of H23,
H19, and corrected H15−Y3 H18/2 are, respectively,
q, 2q−3/2, and 4q³−10q²+10q−7/2. At the zero t residue these
are their full frozen sources. Terms containing positive-
order t are strictly above the comparison weights by the
coefficientwise bounds in 264. Thus this analysis does not
require t to be identically zero. The low rows are the same
adjusted inhomogeneous system as in 265–266.

Let Z19,Z15 be the two remaining high equations after
eliminating i,J,V. Direct substitution gives
\[
Z_{15}+4(q-1)Z_{19}=-\frac52(q-1)(2q-1)(80aH-1).
\]
If q is neither 1 nor 1/2, then a≠0. Scale a to 1 and the
class-one corrections accordingly; H=1/80. Now
Z19=−6(l+2)(K+1/40). If K=−1/40, H23 gives
V=(3l−24)/80. If l=−2, H23 gives V=3K−3/10.
For each option the four low equations with frozen sources
and the two early even rows generate the unit ideal over Q,
even without the already eliminated formulas for i and J.

For q=1 or 1/2, a and l cannot both vanish (H18 would give
i=0, contrary to the early even minimum). In each of the
normalizations a=1 or a=0,l=1, eliminate i,J,V by the high
equations as above, retain H19, and test the inhomogeneous
low rows and early even pair. Each of the four resulting
ideals is the unit ideal over Q. This treatment includes
all low pivots and does not divide by l+2.

Run replay-outer-beta3-early-even-punit-high-e-zero-t.sh to
regenerate the original coefficients and repeat these exact
checks. The bounded q,t-unit comparison remains open, as do
the lower-e regimes and global parity.
