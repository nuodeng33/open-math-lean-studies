# Lean verification of the A5 finite-group decay bound

[MAISDecay.lean](MAISDecay.lean) models the ReLU logits and the centered
full-table correct-product correlation on a finite group. Parameter squared
norm is the sum of squared weights. Its formal statement concerns the
variational quantity in O52.

| Lean theorem | Verified claim |
| --- | --- |
| `MAIS.Decay.correlation_le_universal` | For all single-neuron weights, the correlation is bounded by squared norm times `1 / (4 √2 · |G|)`. |
| `MAIS.Decay.network_correlation_eq_centered_logits` | The sum of the single-neuron correlations agrees with the centered full-table correlation of the actual summed network logits. |
| `MAIS.Decay.network_bound_iff` | At every positive finite width, the admissible upper bounds for the ratio are exactly the single-neuron upper bounds. |
| `MAIS.Decay.sign_character_values` | For `u = v = χ` and `w = √2 χ`, the correlation is `√2 / 2` and squared norm is `4 · |G|`. |
| `MAIS.Decay.index_two_ratio_isGreatest` | On any group with an index-two subgroup, the maximal correlation-to-norm ratio is exactly `1 / (4 √2 · |G|)` at every positive finite width. |
| `MAIS.Decay.half_sets_cosets` | Three half-size sets with `A * B ⊆ D` yield a common normal subgroup of index two, exact cosets for `A,B`, and `D = A * B`. |

The Lean development includes the last group-theoretic step in the
necessity direction. The preceding deduction of half-sets from equality
in the analytic estimates, compact attainment on general groups, the
cross-entropy decay transition and trajectory conclusions remain in the
[mathematical proof](../MAIS-O52/EXTREMIZERS.md) and
[threshold argument](../MAIS-O52/EXACT-DECAY-THRESHOLD.md).

Run `lake exe cache get` and `lake build` in this directory using the
pinned Lean toolchain. [verification-decay.txt](verification-decay.txt)
records the local compilation against the pinned mathlib build and the
axiom reports for the formal results.
