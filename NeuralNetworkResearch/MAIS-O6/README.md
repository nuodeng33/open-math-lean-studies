# O6 research and verification

The [high-width proof](HIGH-WIDTH-COUNTEREXAMPLE.md) refutes the original conjecture at $p=5$, $H\ge125$. A two-direction quadratic sublevel estimate and an angular integral give the local coefficient lower bound at every exact fit. A full-rank exact fit in the prescribed norm ball has two active mixed-frequency cancelling units and attains the bound $125/2$.

The first non-vacuous width remains a separate problem.

| Requirement at $p=5,H=9$ | Status |
| --- | --- |
| Mixed-frequency exact fit in the required ball with $\lambda\le51.25$ | The [width-nine upper bound](WIDTH-NINE-UPPER-BOUND.md) uses the published width-eight exact model, a 22-dimensional local exact-fit manifold, and a product sublevel-volume estimate after padding. |
| Uniform lower bound on the learning coefficient for exact fits with only single-frequency active units | Open in parts of $4+4+1$. The [occupancy theorem](SINGLE-FREQUENCY-OCCUPANCY.md) gives four types up to exchange. The other three satisfy $\lambda\ge51.5$. The [exact low-rank fits](SINGLE-FREQUENCY-RANK-COUNTEREXAMPLE.md) have ranks 102 and 101 inside the prescribed ball, with $\lambda\ge51.5$ at both. |

Within $4+4+1$, the [uncoupled case](UNCOUPLED-FOURIER-LEARNING-COEFFICIENT.md) has $\lambda\ge51.5$ and the [one-sided case](ONE-SIDED-FOURIER-COUPLING.md) has $\lambda\ge52$. For both-sided coupling, $\lambda\ge51.5$ holds for repeated harmonic pairs with [balanced amplitudes](BALANCED-REPEATED-PAIR-COUPLING.md) or [unequal reciprocal amplitudes](UNEQUAL-REPEATED-PAIR-COUPLING.md). The [full harmonic rank analysis](DOUBLE-COUPLED-FULL-HARMONIC-RANK.md) proves the lower bound for two rank-four harmonic blocks, including the rank-102 case with two shared auxiliary readout lines.

For rank-three harmonic blocks, the [two support-three case](DOUBLE-COUPLED-RANK-THREE-BOUNDS.md#two-quotient-supports-of-size-three) has rank at least 103. The [support-four analysis](DOUBLE-COUPLED-SUPPORT-FOUR.md) excludes several opposite blocks and proves the same rank bound in the nonreal matched-phase case with an opposite rank-four block.

The [complete $4+5$ analysis](FOUR-FIVE-OUTPUT-STRUCTURE.md) gives rank at least 103 for both output dimension pairs $(3,3)$ and $(3,4)$. In the $(3,4)$ case it covers both possible projections of the five-unit mixed plane, including the [noninjective case](FOUR-FIVE-OUTPUT-STRUCTURE.md#noninjective-projection-of-the-five-unit-mixed-plane).

The [complete $3+5+1$ analysis](THREE-UNIT-FOURIER-COUPLING.md#coverage-of-the-351-occupancy) gives $\lambda\ge51.5$ in both line and plane intersection. In the line case two [symbolically replayed slot landings](THREE-UNIT-FOURIER-COUPLING.md#exact-interior-rank-101-witnesses) have exact Jacobian rank 101. Their lower bound uses two quadratic normal terms. The [complete $3+6$ analysis](THREE-UNIT-FOURIER-COUPLING.md#excluding-a-rank-two-constant-channel-in-the-six-unit-orbit) gives $\lambda\ge51.5$ in line intersection and $\lambda\ge52$ in plane intersection.

The high-width proof reuses the Fourier baseline and the regular-fit construction from the [MAIS-A6 ceiling remark](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A6/MAIS-A6.tex#L2035-L2050). The width-nine program builds on the [numerical evidence of Iris Shi and Jess Hunt-Yates](https://github.com/Math-for-AI-Safety/MAIS/issues/21), the [exact O62 constructions of Mitchell Owen](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666), and the [O6 Lean definitions and separation lemmas by xrpd](https://github.com/cslib-community/cslib-frontier/pull/8874). The [Lean scope and replay](../Formal/README.md#o6-quadratic-probes-and-slices) cover the exact square-probe readout, one-dimensional slice estimate and cross-block support lemmas used in the high-width proof.
