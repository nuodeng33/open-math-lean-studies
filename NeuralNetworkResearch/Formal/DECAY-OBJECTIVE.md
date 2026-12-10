# A5 finite-group cross-entropy and the exact decay threshold

[MAISDecayObjective.lean](MAISDecayObjective.lean) formalizes the variational
threshold for the bias-free two-layer ReLU network in the [A5 decay
manuscript](../MAIS-O52/EXACT-DECAY-THRESHOLD.md). Logits sum over the
hidden units. For a group of order `g`, each input pair `(a,b)` has label `a*b`, and the objective
averages its cross-entropy over the full table and adds the decay rate
times the squared Euclidean parameter norm.

| Lean result | Verified claim |
| --- | --- |
| `crossEntropy_eq_centered`, `networkCrossEntropy_eq_centered` | Centering the logits per input gives the exact log-partition minus the centered correct-class logit. The table mean of the latter is the existing network correlation. |
| `log_card_sub_correlation_le_networkCrossEntropy`, `log_card_sub_correlation_lt_networkCrossEntropy` | The mean cross-entropy is at least `log g - C`. A nonzero centered logit makes the bound strict. The proof sums the real supporting-line inequality `1 + x ≤ exp x`. |
| `networkLogits_scale`, `networkSqNorm_scale`, `hasDerivAt_logitScaleObjective` | Parameter scaling by `s ≥ 0` scales both the logits and squared norm by `s²`. In the squared scale `t`, the derivative at zero is the decay penalty minus the correlation of the unscaled direction. |
| `decayObjective_improves_at_small_scales` | A direction whose correlation exceeds its decay penalty strictly improves on the origin at every sufficiently small positive squared scale. |
| `decayThreshold_isGreatest`, `exists_greatest_networkRatio` | The largest single-neuron ratio is attained. At each positive finite width the network ratio also attains its greatest value, by normalization onto a compact unit sphere. |
| `decayObjective_exact_threshold`, `decayObjective_exact_threshold_unique` | At every positive finite width, the origin is a global minimizer exactly at or above the single-neuron threshold. For positive rates in that range, it is the unique minimizer. |
| `isCompact_decayObjective_sublevel`, `decayObjective_subcritical_minimizer` | Positive decay gives compact sublevel sets. Below the threshold at positive decay, a global minimizer exists and has nonzero weights. |
| `decayThreshold_pos`, `decayThreshold_le_universal`, `decayThreshold_eq_universal_of_index_two` | The threshold is positive for nontrivial groups, at most `1/(4√2 · g)`, and equal to that value on groups with an index-two subgroup. |

The manuscript also studies Clarke trajectories, critical flow rates,
the reduced variational formula obtained by optimizing the output weights,
explicit cyclic lower bounds, and spectral selection. Those claims are
outside this module.

## Replay

Run from the Formal directory with the pinned Lean and mathlib in the
Lake project.

```sh
lake exe cache get
lake build MAISDecay
lake env lean -o .lake/build/lib/lean/MAISDecayObjective.olean MAISDecayObjective.lean
```

[verification-objective.txt](verification-objective.txt) records the
local compiler result and the printed axiom dependencies.
