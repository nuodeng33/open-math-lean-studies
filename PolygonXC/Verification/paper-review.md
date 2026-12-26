# AI-assisted mathematical audit of the polygon preprint

I read `PolygonXC/Paper/polygons.tex` as a standalone argument, then compared selected definitions and theorem statements with the Lean source. I did not run Lean. This review makes no assessment of priority or publication status.

**Finding.** I found no substantive gap in the proofs of the polygon bound, the rank-three menu bounds or the finite-width threshold.

- **Ordered ratios.** In a shortest cycle of cost below one, uncrossing interlacing edges of the same direction would give two shorter cycles whose costs still multiply to less than one. Reversing the full cycle and transposing costs preserves minimality. Each descending edge belongs to exactly one ascending interval by its source, even when it jumps across several intervals. The potential inequalities telescope because the last destination has potential 1. An ascending edge with no assigned steps costs at least 1 by the upward bound.
- **Scaled transpose.** Swapping abscissas and slopes transposes the slacks. For `Tᵢⱼ = Cⱼᵢ Hⱼ/Hᵢ`, retaining the middle slack in the product gives precisely the denominator required by the third raw inequality. Applying the potential inequality with reversed indices gives the original scaling `αᵢ = 1/(Hᵢγᵢ)`.
- **Selection and decomposition.** The ten-candidate argument covers ties and coincident maxima. Padding provides the two positions needed on either side of a candidate center. I checked all three residual identities. The branch depends only on row and block, so substituting the endpoint values and deficit produces three fixed generators per block. The two exterior directions bring the total to `M + 5k + 1`. The packing and rounding estimates close the induction at 84. The affine reduction and bounded lift then give `168√n + 6`.
- **Lower bounds and menus.** The subspace retraction preserves the simultaneous equations. Small displacements protect positive slacks in the polygon argument. For dictionaries, zero products remain zero and two distinct slopes recover both coordinates. Counting per assigned class yields `8m ≤ j(r+3)²`. Normalizing nonzero columns gives an affine section of dimension at most two for the upper bound.
- **Tangent curve.** Finite obstructions and compactness give strictly positive error below `min(n,3)`. The width-two obstruction uses two invertible Vandermonde factors. Adjacent samples make the mixed generator nonnegative, and the identity covers the two-row case. The sufficient budget of `n−1` carries no minimality claim.

One wording clarification at lines 545–547 would help. The increasing quantities after the swap are the abscissas and supporting slopes. The transformed ordinates need no monotonicity.

**Revision note.** The final text names the two increasing quantities explicitly.
