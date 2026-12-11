# A strict O6 separation at order five and width nine

At $p=5,H=9$, an exact mixed-frequency fit in the prescribed norm ball has local learning coefficient at most $205/4$. Every exact fit with only single-frequency active neurons has local learning coefficient at least $103/2$. The minimum in the ball is attained. Since $205/4<103/2$, every minimizer has an active mixed-frequency neuron, disproving the conjecture at its first non-vacuous width. [Original statement](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O6.md) · [Independent high-width counterexample](HIGH-WIDTH-COUNTEREXAMPLE.md)

## The mixed upper bound

The [exact width-eight construction](WIDTH-NINE-UPPER-BOUND.md) has Jacobian rank 98 and a 22-dimensional local exact-fit manifold in 120 parameters. A local box using 98 residual directions of size proportional to $\sqrt\varepsilon$ gives width-eight volume bounded below by a constant times $\varepsilon^{49}$. For the padded zero unit, keep its table-shift coordinate and five readout weights in fixed small boxes and give the other nine table directions size proportional to $\varepsilon^{1/4}$. Its residual is quadratic in those table directions at fixed readout, so the product box adds $9/4$ to the volume exponent. The padded fit lies strictly inside the ball and has active mixed-frequency units.

## The single-frequency lower bound

The [occupancy theorem](SINGLE-FREQUENCY-OCCUPANCY.md) proves that all nine units must be active and identifies the possible allocations to the two nonzero orbits and the constant sector, up to exchanging the nonzero orbits.

| Allocation | Lower-bound proof |
| --- | --- |
| $(3,6,0)$ | [Three and six units](THREE-UNIT-FOURIER-COUPLING.md#excluding-a-rank-two-constant-channel-in-the-six-unit-orbit) |
| $(3,5,1)$ | [Three and five units](THREE-UNIT-FOURIER-COUPLING.md#coverage-of-the-351-occupancy) |
| $(4,5,0)$ | [Four and five units](FOUR-FIVE-OUTPUT-STRUCTURE.md) |
| $(4,4,1)$ | [Four, four and one units](FOUR-FOUR-ONE-COVERAGE.md), including parallel and nonaxial shared cases |

In the regular branches the rank contributes at least $103/2$ to the volume exponent. Singular branches use mixed normal derivatives or pairs of normal residuals after solving the regular equations. The [exact rank-101 and rank-102 witnesses](SINGLE-FREQUENCY-RANK-COUNTEREXAMPLE.md) show why a uniform Jacobian-rank argument would fail.

## Attainment in the norm ball

The exact-fit locus intersected with the prescribed closed ball is compact and nonempty. The local coefficient is the supremum of $s$ for which $K^{-s}$ is integrable on a sufficiently small ball, by the sublevel-volume definition and layer integration. For each $s<\lambda(w)$, a ball witnessing integrability at $w$ contains smaller balls about all nearby points. This proves lower semicontinuity on the exact-fit locus and attainment of the minimum.

The upper bound uses Mitchell Owen's exact construction and its algebraic certificate. The conjectured width-nine separation was identified numerically by Iris Shi and Jess Hunt-Yates. The classical proofs here add the local geometry and volume estimates on both sides. The companion Lean modules check selected identities, probes and slice estimates. The upstream Lean statement supplies the original problem definitions and the separation implication. [O62 certificate](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666) · [Numerical report](https://github.com/Math-for-AI-Safety/MAIS/issues/21) · [Upstream Lean statement](https://github.com/cslib-community/cslib-frontier/pull/8874) · [Verified Lean scope](../Formal/README.md#o6-quadratic-probes-and-slices)
