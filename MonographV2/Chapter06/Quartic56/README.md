# Chapter 6 · From physical histories to the Euclidean error

The [inspection record](Evidence/Inspect.log) checks the declarations in the new modules. The [manifest](manifest.json) binds each outside import to its source and its compiled object. In particular the polynomial avoidance proof is the same one as in [Chapter 4](../../Chapter04/Lean/Ch4/PolynomialAvoid.lean).

- [Recording the multiplications](src/Ch6Upper/Plane56Record.lean) retains ordered input degrees and the degree of the new pivot after eliminating earlier registers. A new readout of a fresh degree spans the same extension as the product that created it.
- [The section polynomial](src/Ch6Upper/Plane56LargeReadout.lean) places the 50 high coefficients, the cubic and the varying quartic in their actual positions. The low rows are set to zero. The large-quartic estimate supplies a scale bound for the tilted chart.
- [The error comparison](src/Ch6Upper/Plane56Thin.lean) uses the full Euclidean coefficient sphere. Given an exceptional polynomial, deleting its zero set outside a retained cone changes the worst distance by at most a factor controlled by dimension and degree. The final lemma obtains such a polynomial from the stated thinness assumption.

## Changes of variable

The [axis estimate](src/Ch6Upper/Plane56AxisScale.lean) tracks the factor $2^{-132}$ through monic normalization and translation by $-3/112$. Every affected row of index 3 through 54 lies within $2^{-92}$ of its reference value. The [translation estimate](src/Ch6Upper/Plane56AxisTranslate.lean) bounds a row using only rows at or above it. [Translating a physical history](src/Ch6Upper/Plane56DominantTranslate.lean) preserves every recorded degree, even when the new pivot is obtained by cancellation.

Use Python 3.11 or later, from the repository root.

~~~sh
python -B MonographV2/Chapter06/Quartic56/replay.py
python -B MonographV2/Chapter06/Quartic56/test_replay.py
~~~

The first command checks the saved source graph, evidence and audits. Add `--build` with Lean 4.37.1 on PATH and a prepared `StructureCompetition/Lean/.lake/packages` to rebuild from source and run the kernel checker. A different package directory can be specified with `--packages`.
