# Lean verification of the O44(1) quantitative estimates

[MAISCoherence.lean](MAISCoherence.lean) checks the quantitative core of
the [strict separation proof](../MAIS-O44/STRICT-SEPARATION.md) for three
planar features, with `0 < q ≤ 10⁻²⁴` and penalty weight `q/6`. The
[independent mathematical review](../MAIS-O44/STRICT-REVIEW.md) covers the
full witness.

| Lean theorem | Verified claim |
| --- | --- |
| `frame_energy_sos` | The energy of any three actual planar vectors minus `3/5` is exactly the sum of the trace, squared column-length, and centered frame-matrix terms. |
| `regularized_frame_cap` | Energy at most `3/5 + 2·10⁻¹¹` forces each squared column length into `(0.799, 0.801)` and every normalized absolute inner product to at most `11/20`. |
| `equilateral_trial_gram`, `equilateral_trial_upper`, `clip_normSq` | An explicit equilateral triple has the claimed Gram entries and ordered penalty `24/25`. The trial loss estimates imply the normalized objective bound. Radial clipping truncates the squared length at one. |
| `pair_cost_integral`, `pair_cost_relu_integral`, `antipodal_pair_cost` | For `0 ≤ d ≤ 1`, both the iterated uniform-square integral of `min(x,dy)²` and the squared ReLU comparison residual equal `d²/3 - d³/6`. The two antipodal comparison rows weighted by `q²` cost `q²/3`. |
| `unit_directions_ordered_squares`, `pair_cost_of_capped_directions` | The six ordered squared inner products of three planar unit directions sum to at least `3/2`. Under the cap `3/5` and the positive-inner-product bound, their comparison pair cost is at least `(7/30)(3/2 - 15000q)`. |
| `regularized_sublevel_witness` | The normalized trial upper bound and the lower bound from the singleton risks imply no clipping occurs, task loss below `q/3 - q²/4`, positive column lengths, and coherence at most `11/20`. |
| `unregularized_numeric_gap`, `unregularized_sublevel_exclusion` | The analytic lower bound on `L/q²` exceeds `1/3 + 1/61`, and the pair-risk and positive-inner-product hypotheses exclude coherence at most `3/5` throughout the unregularized trial sublevel. |

The sublevel theorems take the corresponding loss estimates as
hypotheses. Deriving those estimates from the sparse-uniform input law
requires the active-set probability decomposition and the loss estimates
for trial, singleton, and pair events with freely varying biases. The
global minimizer existence and transfer from the two sublevels to the
full minimizer sets are proved in the manuscript and remain outside the
Lean module.

## Replay

Run `lake exe cache get` and `lake build` in this directory with the
pinned Lean toolchain. [verification-coherence.txt](verification-coherence.txt)
records the build and the dependencies printed by Lean.

