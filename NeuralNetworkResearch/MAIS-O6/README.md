# O6 research and verification

The [high-width proof](HIGH-WIDTH-COUNTEREXAMPLE.md) refutes the original conjecture at $p=5$, $H\ge125$. A two-direction quadratic sublevel estimate and an angular integral give the local coefficient lower bound at every exact fit. A full-rank exact fit in the prescribed norm ball has two active mixed-frequency cancelling units and attains the bound $125/2$.

The [width-nine proof](WIDTH-NINE-COUNTEREXAMPLE.md) gives a strict separation at the first non-vacuous width. Every minimizer in the specified ball has an active mixed-frequency neuron because $205/4<103/2$.

| Requirement at $p=5,H=9$ | Status |
| --- | --- |
| Mixed-frequency exact fit in the required ball with $\lambda\le51.25$ | The [width-nine upper bound](WIDTH-NINE-UPPER-BOUND.md) uses the published width-eight exact model, a 22-dimensional local exact-fit manifold, and a product sublevel-volume estimate after padding. |
| Uniform lower bound on the learning coefficient for exact fits with only single-frequency active units | All four types from the [occupancy theorem](SINGLE-FREQUENCY-OCCUPANCY.md) satisfy $\lambda\ge51.5$. The [exact low-rank fits](SINGLE-FREQUENCY-RANK-COUNTEREXAMPLE.md) have ranks 102 and 101 inside the prescribed ball, with $\lambda\ge51.5$ at both. |

The [complete $4+4+1$ coverage](FOUR-FOUR-ONE-COVERAGE.md) includes both-sided coupling, in addition to the uncoupled and one-sided cases. It uses the scalar quotient supports and the harmonic ranks, including the singular principal-landing and shared-line branches.

For rank-three harmonic blocks, the [two support-three case](DOUBLE-COUPLED-RANK-THREE-BOUNDS.md#two-quotient-supports-of-size-three) has rank at least 103. A [support-three split opposite repeated auxiliary harmonics](DOUBLE-COUPLED-RANK-THREE-BOUNDS.md#a-quotient-split-opposite-repeated-auxiliary-harmonics) also satisfies $\lambda\ge51.5$. The [support-four analysis](DOUBLE-COUPLED-SUPPORT-FOUR.md) gives $\lambda\ge51.5$ throughout that branch, including aligned matched phases. The [repeated auxiliary pair opposite a reflected pair](DOUBLE-COUPLED-REPEAT-REFLECTION.md) has rank at least 103.

With two shared auxiliary readout lines, the [rank-three analysis](DOUBLE-COUPLED-RANK-THREE-BOUNDS.md#two-shared-readout-lines-with-nonzero-offsets) includes rank 101 and 102 points with mixed normal obstructions. The [exactly one zero offset case](DOUBLE-COUPLED-ONE-ZERO-SHARED.md) has the same $51.5$ lower bound, with a normal obstruction at the exceptional rank-102 point.

The [complete $4+5$ analysis](FOUR-FIVE-OUTPUT-STRUCTURE.md) gives rank at least 103 for both output dimension pairs $(3,3)$ and $(3,4)$. In the $(3,4)$ case it covers both possible projections of the five-unit mixed plane, including the [noninjective case](FOUR-FIVE-OUTPUT-STRUCTURE.md#noninjective-projection-of-the-five-unit-mixed-plane).

The [complete $3+5+1$ analysis](THREE-UNIT-FOURIER-COUPLING.md#coverage-of-the-351-occupancy) gives $\lambda\ge51.5$ in both line and plane intersection. In the line case two [symbolically replayed slot landings](THREE-UNIT-FOURIER-COUPLING.md#exact-interior-rank-101-witnesses) have exact Jacobian rank 101. Their lower bound uses two quadratic normal terms. The [complete $3+6$ analysis](THREE-UNIT-FOURIER-COUPLING.md#excluding-a-rank-two-constant-channel-in-the-six-unit-orbit) gives $\lambda\ge51.5$ in line intersection and $\lambda\ge52$ in plane intersection.

The high-width proof reuses the Fourier baseline and the regular-fit construction from the [MAIS-A6 ceiling remark](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A6/MAIS-A6.tex#L2035-L2050). The width-nine program builds on the [numerical evidence of Iris Shi and Jess Hunt-Yates](https://github.com/Math-for-AI-Safety/MAIS/issues/21), the [exact O62 constructions of Mitchell Owen](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666), and the [O6 Lean definitions and separation lemmas by xrpd](https://github.com/cslib-community/cslib-frontier/pull/8874). The [Lean scope and replay](../Formal/README.md#o6-quadratic-probes-and-slices) cover the exact square-probe readout, one-dimensional slice estimate and cross-block support lemmas used in the high-width proof.
