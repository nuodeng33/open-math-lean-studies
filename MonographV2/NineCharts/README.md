# Nine points for a weighted specialization of ordered chart B

Chapter 3 mentions a weighted target curve besides the ten-preimage cube. The [original expansion](Lean/NineWire.lean) and [choice of weights](Lean/NineFamily.lean) fix the centered map and the exact integral label of that curve. [Filtering by weight](Lean/NineRows.lean) identifies the scale-zero rows, including multiplicities. The rescaled prefix guard is the displayed fourth power times a polynomial in the new inputs.

The arithmetic stage encloses nine real solutions of the initial system in separate boxes. [Interval operations](Lean/NineInterval.lean) use 512 fractional bits and outward division. Their secant semantics, [matrix estimates](Lean/NineIntervalBounds.lean) and [fixed point argument](Lean/NineIntervalRoot.lean) specialize the corresponding proofs in MatrixCertificates. The [row calculation](Lean/NineJet.lean) encloses every secant in the ball of twice the chosen radius. The [test](Lean/NineCheck.lean) gives existence in the smaller ball and a Lipschitz constant of one half for the correction map. Each inverse in a data file is only an integer matrix scaled by a power of two. Its adequacy and the nonzero guard must follow from the kernel checks.

The [plan](Plan.json) pins each source. Run `python -B nine.py` to inspect the graph. See the [workflow](../../.github/workflows/nine-charts.yml) for strict compilation on Lean 4.37.1. No count on the entire real target space is intended.

The [analytic continuation](Lean/NineContinuation.lean) works in the scale and all 31 labels at once. The [ordered lift](Lean/NineOrderedLift.lean) proves regularity in all 33 original coordinates. The [result for the actual curve](Lean/NinePublished.lean) gives one two-sided threshold and nine different real tuples. The same threshold works for all centered labels in a neighborhood of the one printed in the book.

## The two reflection loci and their incidence

The [three dimension bounds](Lean/DefectDimensions.lean) in Section 3.5 are independent of the weighted example. At a point over any characteristic-zero field, the coordinates of the fixed source generate a field of transcendence degree at most 15 if the indicated normal map has deficient rank. The simultaneous incidence has bound 5 on the base coordinates, at most 7 with the two low readouts, and image dimension strictly smaller than 8. These estimates retain all mixed equations.
