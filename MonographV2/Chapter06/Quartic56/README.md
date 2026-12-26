# Chapter 6 · From physical histories to the Euclidean error

The [inspection record](Evidence/Inspect.log) checks the declarations in the new modules. The [manifest](manifest.json) binds each outside import to its source and its compiled object. In particular the polynomial avoidance proof is the same one as in [Chapter 4](../../Chapter04/Lean/Ch4/PolynomialAvoid.lean).

- [Recording the multiplications](src/Ch6Upper/Plane56Record.lean) retains ordered input degrees and the degree of the new pivot after eliminating earlier registers. A new readout of a fresh degree spans the same extension as the product that created it.
- [The section polynomial](src/Ch6Upper/Plane56LargeReadout.lean) places the 50 high coefficients, the cubic and the varying quartic in their actual positions. The low rows are set to zero. The large-quartic estimate supplies a scale bound for the tilted chart.
- [The error comparison](src/Ch6Upper/Plane56Thin.lean) uses the full Euclidean coefficient sphere. Given an exceptional polynomial, deleting its zero set outside a retained cone changes the worst distance by at most a factor controlled by dimension and degree. The final lemma obtains such a polynomial from the stated thinness assumption.

## Changes of variable

The [axis estimate](src/Ch6Upper/Plane56AxisScale.lean) tracks the factor $2^{-132}$ through monic normalization and translation by $-3/112$. Every affected row of index 3 through 54 lies within $2^{-92}$ of its reference value. The [translation estimate](src/Ch6Upper/Plane56AxisTranslate.lean) bounds a row using only rows at or above it. [Translating a physical history](src/Ch6Upper/Plane56DominantTranslate.lean) preserves every recorded degree, even when the new pivot is obtained by cancellation.

## Recovering the full coefficient vector

The [program equivalence](src/Ch6Upper/Plane56AxisAccess.lean) identifies the sequential computation predicate with membership in a register space built with the same number of products. An output of degree 56 needs a nonlinear first product. This allows the [restoration lemma](src/Ch6Upper/Plane56RestoreRows.lean) to set rows 0, 1 and 2 independently after changing variables.

The [axis readout](src/Ch6Upper/Plane56AxisSeed.lean) and [top-coefficient comparison](src/Ch6Upper/Plane56AxisRatio.lean) use an explicit local inclusion around the translated reference polynomial. The [boundary proof](src/Ch6Upper/Plane56AxisBoundary.lean) supplies this neighborhood from the certified inverse, including the full polynomial readout on the original circuit.

## The original distance and the interval criterion

The [sphere theorem](src/Ch6Upper/Plane56FullSphere.lean) shows that restricting the supremum to vectors of the prescribed exact degree gives the same value as maximizing on the full coefficient sphere. The [gap theorems](src/Ch6Upper/Plane56FullDensity.lean) identify strict positivity with an actual gap for seven products at degree 44 and eight products at degree 56. The [estimate with exponent 53/2](src/Ch6Upper/Plane56LowerCompare.lean) uses this certified inclusion.

The [horizontal and tilted sections](src/Ch6Upper/Plane56SectionModel.lean) use a common block of 50 high coefficients. The [tail calculation](src/Ch6Upper/Plane56SectionTails.lean) keeps the original degrees and readout constraints. The [equivalence in original coordinates](src/Ch6Upper/Plane56SectionOriginal.lean) proves that the following conditions are equivalent.

- The open gap for eight products at degree 56 is nonempty.
- The maximum full error is positive.
- The typical cost at degree 56 exceeds eight.
- At one high block, the projection of a component of the tilted complement has a point in common with the vacancy of a horizontal slice.
- The graph test fails at a rational high block and rational slice parameter for some positive rational tolerance.

No existence claim follows solely from these equivalences.

### Endpoints, contacts and maximal disks

The [endpoint argument](src/Ch6Upper/Plane56SectionEndpoints.lean) proves attainment and locates contacts of a maximal disk. The [quantitative bounds](src/Ch6Upper/Plane56SectionBounds.lean) apply when the overlap is nonempty. If $r$ is the inradius of the chamber, $d$ its projection width, and $w$ the overlap width, the piece has inradius between $rw/d$ and $\min(r,w/2)$. The overlap witness records contacts and the component condition for the original gap criterion.

The [exterior realization](src/Ch6Upper/Plane56ExteriorWord.lean) uses both certified sign ranges. It bounds the part of each line on which the tilted program can miss a value. [The end intervals](src/Ch6Upper/Plane56Tips.lean) have the same bound in the original high-coefficient variables.

### Comparison with the entire image

The [upper estimate](src/Ch6Upper/Plane56UpperCompare.lean) uses one Lipschitz bound on the common compact interval. Combining it with the certified boundary estimate gives the [two inequalities of Section 6.8](src/Ch6Upper/Plane56JointEstimate.lean). If $J$ is the maximum of the smaller of the two section errors on the closed unit box, and $e_8$ is the worst distance to the full eight-product image on the Euclidean unit sphere, then

$$c e_8^{53/2} \le J \le C e_8$$

for positive constants $c,C$. In particular $J>0$ is equivalent to a nonempty open gap at degree 56. The transfer of a gap to degree 44 for seven products still needs the [dense-set control hypothesis](src/Ch6Upper/Plane56Conditional.lean).

Use Python 3.11 or later, from the repository root.

~~~sh
python -B MonographV2/Chapter06/Quartic56/replay.py
python -B MonographV2/Chapter06/Quartic56/test_replay.py
~~~

The first command checks the saved source graph, evidence and audits. Add `--build` with Lean 4.37.1 on PATH and a prepared `StructureCompetition/Lean/.lake/packages` to rebuild from source and run the kernel checker. A different package directory can be specified with `--packages`.
