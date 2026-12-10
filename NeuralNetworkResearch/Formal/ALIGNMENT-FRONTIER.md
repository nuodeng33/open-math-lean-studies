# MAIS O48(1) in Lean

[MAISAlignmentFrontier.lean](MAISAlignmentFrontier.lean) proves the zero impurity threshold for every pair of natural-number dimensions $1 \le k < m$ and every sparsity $0 < S < 1$. It includes the single-hidden-unit case. The input measure is the finite product of $S\delta_0+(1-S)\operatorname{Unif}[0,1]$. The population loss integrates the sum of squared reconstruction errors of the two-layer ReLU autoencoder. Both layers include arbitrary biases.

- `admissible_iff_monosemanticity` and `frontier_eq_index_inf` connect the feasibility predicate and population infimum to the minimum over the nonzero encoder rows of their largest squared-weight fraction. An all-zero encoder has index one.
- `aligned_loss_lower` splits off each unread coordinate in the product measure and uses its exact variance. `frontier_zero` shows equality by embedding the coordinate projection with mean predictions for the other coordinates.
- `tilted_trial_exists` realizes the tilted pair in the same network, with the other $k-1$ hidden units storing separate coordinates exactly. The paired population integral is identified with the atom, axes, and square mixture integrated in [MAISTiltedPair.lean](MAISTiltedPair.lean).
- `frontier_tilt_exact_budget` proves the explicit bound from the first part of the proof. `frontier_strict` gives strict improvement for every positive impurity budget. `o48_part1` evaluates the threshold infimum.
- `impurityThreshold_zero_width` gives the empty-improvement-set convention when the hidden width is zero.

[Verification log](verification-alignment-frontier.txt)
