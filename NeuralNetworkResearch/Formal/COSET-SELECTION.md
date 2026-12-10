# Lean certificate for two S₅ multiplication circuits

[MAISCosetSelection.lean](MAISCosetSelection.lean) uses mathlib's `Equiv.Perm (Fin 5)`, its permutation sign homomorphism, and the ReLU logits in [MAISDecay.lean](MAISDecay.lean). Inputs are arbitrary permutations `a` and `b`, the correct label is `a * b`, and the other labels are evaluated through `a⁻¹ * c * b⁻¹`.

## Exact scope

| Lean theorem | Certificate |
| --- | --- |
| `five_relu_logits`, `four_parity_relu_logits` | The actual ReLU sums give the centered point-stabilizer scores and the centered four-point-plus-parity scores, respectively. |
| `s5_circuit_margins` | The 125-cell and 104-cell circuits uniquely predict every product. For positive point boost `t` and nonnegative parity boost, the correct logit exceeds every competing logit by at least `2 * t` and `t`, respectively. |
| `s5_width128_circuits` | Dividing one cell's output among identical gates gives two 128-cell networks with exactly the original logits. Every slot has a strictly positive gate on some input. |
| `five_balance_endpoints` | Exact mass numerators and denominators at exponential boosts 9/5 and 2, and the strict bracket around the five-point balance target. |
| `five_balanced_boost` | Exact fixed-point histograms and the intermediate value theorem certify a point boost strictly between log(9/5) and log 2 with the required deficit for all five stabilizers. |
| `four_parity_balance` | Exact partition weight 84,938, individual point-stabilizer weight 32,288 and even-parity weight 74,408. At the common decay the deficits are `10 * κ` and `2 * κ`. Every incorrect one-sided point coset has weight at least 12,331, which yields the strict slack required by the mixed-gate inequality. |
| `four_parity_weights_eq_exp` | Each exact integer weight is 81 times the exponential of its four-point-plus-parity score before centering. |
| `s5_common_decay_classification` | At the boosts in the common-decay construction, both width-128 networks uniquely classify every product. The five-point gap is strictly above 2 log(9/5), and the four-point-plus-parity gap is at least log 2. |

The width-128 theorem uses the output-splitting version of the ReLU identity. The norm-balanced factorization, full-space local minima, Clarke trajectory trapping and convergence, Gaussian basin probabilities, and spectral key-set conclusions are classical arguments in [TASK-IMPROVING-SELECTION.md](../MAIS-O57/TASK-IMPROVING-SELECTION.md) and [LIVE-REPLICATION.md](../MAIS-O57/LIVE-REPLICATION.md). [Verification record](verification-coset-selection.txt).

