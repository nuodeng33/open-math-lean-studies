# Chapter 10, §§10.5–10.11 · Quantifiers and proof locations

These notes distinguish the hypotheses of the main conclusions from those of the supporting calculations.

## §10.5 · Prefix families

The [dimension estimate](../FamilyBound/Lean/FamilyBoundMonic.lean) applies before selecting a prefix for a particular target. The image at an exact degree above three times the old maximum degree can be dense or have interior only under [the bound in (B1)](../FamilyBound/Lean/FamilyBound.lean). The [affine-orbit examples](../InputOrbits/Lean/OrbitTable.lean) give the middle targets exactly. They leave the last density maxima within the indicated intervals.

## §10.6 · Seven marks

- **Corrections to the finite chart.** The reconstruction requires $p>0$ and $auh\ne0$. The missing condition $h\ne0$ is needed in $D=(ab-2pe)/(2h)$. Both degree-twelve operands are monic. The separation $\sqrt p$ concerns their degree-eight coefficients. [SevenRecoverLocal.lean](../../MonographV2/FiberDetails/Lean/SevenRecoverLocal.lean) gives the oriented difference in `local_reconstruction`. The coordinate determinant $977927$ modulo $1000003$ refers to the unscaled coordinates of the second example, as in [SevenPivotValue.lean](../../MonographV2/FiberDetails/Lean/SevenPivotValue.lean), `coordinate_determinant`.
- In [SevenSectionFinal.lean](../../MonographV2/ChapterTenMarks/Lean/SevenSectionFinal.lean), `all_regular_pairs` gives **one open neighborhood per example** shared by all 21 pairs. For the second example, [SevenChamberJoint.lean](../../MonographV2/ChapterTenMarks/Lean/SevenChamberJoint.lean), `seven_chamber_theorem`, keeps the same branches for the local prefix counts $1,16,17,19,21$ and all sufficiently small positive slice radii. The spheres have 840 vertices, 1820 edges and 982 regions.

The [direct computation at 2,065,961](../MarkAlternate/Lean/MarkAltAll.lean) uses both examples. For each pair it checks the determinant and three columns of the inverse. The [coefficient interpretation](../MarkAlternate/Lean/MarkAltPolynomial.lean) identifies the entries with the ordinary polynomial differential.

## §10.7 · Ordinary targets

- [ProgramSelection.lean](../../MonographV2/PhysicalFive/Lean/ProgramSelection.lean), `regular_analytic_program` and `Selection.realizes`, assume $\tau\ne0$, nonzero leading coefficient, a fitted solution and regularity. The weights vary analytically in all 45 target coordinates and are bounded on compact subsets. [SevenAnalyticCrossing.lean](../../MonographV2/PhysicalFive/Lean/SevenAnalyticCrossing.lean), `simultaneous_analytic_lines`, gives one neighborhood for the three persistent branches.
- [Chapter10PrintedBoxes.lean](../../MonographV2/PhysicalFive/Lean/Chapter10PrintedBoxes.lean), `printed_boxes`, fixes both boxes, a weight bound and a common $r_0>0$ before the eleven counts. Each count has its own nonempty open direction set. For $0<|r|<r_0$ the inner count is $m$ and the outer count is ten.

## §10.8 · One decomposition, all real directions

- For each centered monic degree-44 target, fix the weak decomposition **before** choosing any nonzero real pair $(a,b)$. The two added products and their readouts may depend on the direction. Joint obstruction concerns two members independent modulo the prefix, with both approximants capped at degree 24 before taking limits. See [SelectedPlane.lean](../../StructureCompetition/Lean/StructureCompetition/PencilSelection/SelectedPlane.lean), `SelectedPlane.direction` and `SelectedPlane.pairs`.
- **Correction to the box argument.** The contraction center and original guard center differ by less than $2^{-199}$ per coordinate. The solution lies within $2^{-101}$ of the contraction center and hence inside the original radius $2^{-100}$. See [BothSeed.lean](../../MonographV2/FiberDetails/Lean/BothSeed.lean), `original_box_of_solution`, and [BothSelected.lean](../../MonographV2/FiberDetails/Lean/BothSelected.lean), `linked_bounded_tail`. A common sufficiently negative tail works for all targets with a prescribed bound on their lower coefficients. The numerical margins refer to normalized data. For the two root brackets, signs and ratios, the [interval proof](../SeedGuards/Lean/OriginalSeedGuards.lean) covers the full original box using radius $2^{124}+2^{25}$ in units of $2^{-224}$.
- [WeakFiberSelected.lean](../../MonographV2/FiberDetails/Lean/WeakFiberSelected.lean), `selected_regular_patch`, gives the same selected pencil a two-dimensional local fiber in the full 45-parameter family. The six-product individual lower bound has the generic-target qualification in [GenericSelection.lean](../../StructureCompetition/Lean/StructureCompetition/PencilSelection/GenericSelection.lean), `generic_selection`.

## §§10.9–10.10 · Widths, moments and translation

- [Upper.lean](../../StructureCompetition/Lean/StructureCompetition/SharedReadout/Upper.lean), `two_dimensional`, assumes positive one-program width and exact extension through a codimension-two subspace. The limit and distribution in [Universal.lean](../../StructureCompetition/Lean/StructureCompetition/SharedReadout/Universal.lean), `universal_limit` and `actual_distribution`, concern a shared family. Distribution requires asymptotically optimal lists and closest angles.
- [Comparison.lean](../../StructureCompetition/Lean/StructureCompetition/MomentComparison/Comparison.lean), `comparison_all`, assumes moment preservation and the bounded-cost closure test for each unit target. It gives $E_L^2\le C R_K$ and, when $E_L^2\le1/2$, $R_L\le C R_K$.
- [Mixture.lean](../../StructureCompetition/Lean/StructureCompetition/TranslatedMatrices/Mixture.lean), `finite_mixture`, allows individual constants and starting times. For a sum of rank $k$, the thresholds $\kappa>2k$ for vanishing on the perpendicular block and $\kappa>4k-2$ for positivity and range containment are strict.

## §10.11 · The comparison model

- [Literal.lean](../../StructureCompetition/Lean/StructureCompetition/IsolatedGaps/Literal.lean), `literal_positive` and `literal_zero`, isolate any chosen budget among 6, 7 and 8 under the stated fold rule and actual adjoining gates. This conclusion concerns that comparison model.
- [FoldRegular.lean](../../MonographV2/FiberDetails/Lean/FoldRegular.lean), `regular_readout`, keeps the prescribed complement and nonzero fold parameter. [RestoredFold.lean](../../MonographV2/OrdinaryFold/Lean/RestoredFold.lean), `original_readout`, gives a bijective differential in ordinary coefficients for every translation and either sign of nonzero dilation, with nonzero leading multiplier.

## Verification scope

The proofs in this note were compared to the book and checked with their original imports. See the saved records for [the seven marks](../MarkKernelReceipts/README.md), [the two ordinary transitions](../PhysicalSupplementReceipts/README.md), [the five original applications](../OriginalTenKernelReceipts/README.md), [the numerical bounds](../ClosingKernelReceipts/README.md), [the full fibers](../FiberKernelReceipts/README.md), and [the restored coordinates](../OrdinaryKernelReceipts/README.md). Local experiments with abbreviated imports were excluded from the evidence.
