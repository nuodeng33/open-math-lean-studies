# O6 research and verification

The [high-width proof](HIGH-WIDTH-COUNTEREXAMPLE.md) refutes the original conjecture at $p=5$, $H\ge250$. It proves a local coefficient lower bound at every exact fit by an output small-ball estimate, then supplies a full-rank exact fit in the prescribed norm ball with two active mixed-frequency cancelling units. Its coefficient $125/2$ attains that bound.

The first non-vacuous width remains a separate problem.

| Requirement at $p=5,H=9$ | Status |
| --- | --- |
| Mixed-frequency exact fit in the required ball with $\lambda\le51.25$ | The [width-nine upper bound](WIDTH-NINE-UPPER-BOUND.md) uses the published width-eight exact model, a 22-dimensional local exact-fit manifold, and a product sublevel-volume estimate after padding. |
| Uniform lower bound on the learning coefficient for exact fits with only single-frequency active units | Open. The [exact low-rank fits](SINGLE-FREQUENCY-RANK-COUNTEREXAMPLE.md) have ranks 102 and 101 inside the prescribed ball. The normal quadratic calculations give $\lambda\ge51.5$ at both fits. The [occupancy theorem](SINGLE-FREQUENCY-OCCUPANCY.md) leaves four possible orbit-count types up to exchange, and the [uncoupled four-plus-four case](UNCOUPLED-FOURIER-RANK.md) has an exact rank formula. The [uniform LLC bound](UNCOUPLED-FOURIER-LEARNING-COEFFICIENT.md) gives 51.5 for the entire uncoupled case, including the two low-rank fits. |

The high-width proof reuses the Fourier baseline and the regular-fit construction from the [MAIS-A6 ceiling remark](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A6/MAIS-A6.tex#L2035-L2050). The width-nine program builds on the [numerical evidence of Iris Shi and Jess Hunt-Yates](https://github.com/Math-for-AI-Safety/MAIS/issues/21), the [exact O62 constructions of Mitchell Owen](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666), and the [O6 Lean definitions and separation lemmas by xrpd](https://github.com/cslib-community/cslib-frontier/pull/8874). The new [Lean scope and replay](../Formal/README.md#o6-quadratic-probes-and-slices) cover the exact square-probe readout and the one-dimensional slice estimate used in the high-width proof.
