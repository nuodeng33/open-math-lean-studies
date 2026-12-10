# Claims, evidence, and research status

| Manuscript result | Source argument | Reproducer coverage |
| --- | --- | --- |
| Theorem 1, variational threshold, minimizers and global collapse | [Threshold derivation](../../MAIS-O52/EXACT-DECAY-THRESHOLD.md), sections 1 and 2 | Lean verifies the static threshold and minimizer statements. The Clarke collapse argument is classical. |
| Theorem 1, universal bound and all equality cases | [Extremizer proof](../../MAIS-O52/EXTREMIZERS.md) | Enumerates all balanced product rectangles in $S_3$ and checks all four sign-witness phases in $S_3$ and $S_5$ |
| Proposition 3, odd cyclic lower bound | [Cyclic calculation](../../MAIS-O52/EXACT-DECAY-THRESHOLD.md), section 4 | Replays triangular counts and the squared constant for every odd order from 3 through 101 |
| Theorem 2, critical $t^{-1/2}$ rate and a trajectory with $\|\theta(t)\|\sim g\sqrt{2/t}$ | [Critical-rate proof](../../MAIS-O52/EXTREMIZERS.md) | Replays both gradients at rational softmax mean signs and checks the squared norm prefactor $(2\sqrt g)^2g/2=2g^2$ |
| Theorem 4, sign-only and empty key sets | [Scaled-loss argument](../../MAIS-O57/CRITICAL-SIGN-SELECTION.md) | General proof by the stratifiable chain rule, a monotone quotient, and compactness |
| Theorem 5, two full-width perfect classifiers at common subcritical decay on $S_5$ | [Coset construction](../../MAIS-O57/TASK-IMPROVING-SELECTION.md) · [Separate AI proof review](../../MAIS-O57/TASK-SELECTION-REVIEW.md) · [Replicated attraction proof](../../MAIS-O57/LIVE-REPLICATION.md) | Exact point-mass bracket, balance at common decay, coset masses, character multiplicities, margins, and dormant-neuron saddle directions |
| Theorem 5, the empirical candidate key sets at a second decay | [Coset construction](../../MAIS-O57/TASK-IMPROVING-SELECTION.md) | Exact masses, correct-label probabilities, double averages, mixed-gate slopes, tie counts, and dormant-neuron descent |
| Theorem 5, convergence for every complete Clarke trajectory from open sets | [Replicated attraction proof](../../MAIS-O57/LIVE-REPLICATION.md) | Analytic proof by convexity on the tied-gate face, Hessian control transverse to boost redistribution inside the face, a linear energy bound off the face, and finite path length |

## Lean verification of parts of Theorem 1

The compiled module `MAIS.Decay` checks the following conclusions about the finite ReLU multiplication table:

- `network_correlation_eq_centered_logits` identifies the sum of neuron correlations with the centered correlation of the actual network logits. `network_bound_iff` establishes width independence of the admissible correlation bounds.
- `correlation_le_universal` and `network_correlation_le_universal` establish the universal bound for one neuron and for arbitrary finite width.
- `sign_character_values` checks the correlation and squared norm of the sign witness. `index_two_ratio_isGreatest` certifies that the universal bound is attained and is the exact maximal ratio at every positive finite width when the group has an index-two subgroup.
- `half_sets_cosets` recovers the common index-two subgroup from the half-size product sets. The manuscript derives the half-size equality hypotheses and classifies the neural extremizers.

The compiled [MAISDecayObjective module](../../Formal/MAISDecayObjective.lean) uses the normalized full-table mean cross-entropy and Euclidean squared weight decay from the manuscript.

- `decayThreshold_isGreatest` shows that the maximum single-neuron correlation-to-squared-norm ratio is attained.
- `decayObjective_exact_threshold` identifies the exact criterion at every positive finite width. The origin minimizes the objective precisely at or above this threshold. `decayObjective_exact_threshold_unique` verifies strict uniqueness there for positive decay. `decayThreshold_eq_universal_of_index_two` identifies the threshold on groups with an index-two subgroup.
- `isCompact_decayObjective_sublevel`, `exists_decayObjective_minimizer`, and `decayObjective_subcritical_minimizer` verify compact sublevels and attainment for positive decay, with a nonzero solution below the threshold.

The deduction of half-size sets from equality in the analytic estimates, full classification of the neural extremizers, reduced variational formula, odd cyclic bounds, Clarke flow, critical rate, and spectral events use the manuscript proofs for those conclusions. [Correlation scope](../../Formal/DECAY.md) · [Correlation axiom report](../../Formal/verification-decay.txt) · [Objective scope](../../Formal/DECAY-OBJECTIVE.md) · [Objective axiom report](../../Formal/verification-objective.txt)

## Lean verification of parts of Theorem 5

[MAISCosetSelection](../../Formal/MAISCosetSelection.lean) verifies the centered logit formulas of the two perfect classifiers in the actual ReLU network definition and the all-input correct-label margins $2t$ and $t$ for positive point boost $t$ and nonnegative parity boost. The theorems are `five_relu_logits`, `four_parity_relu_logits`, and `s5_circuit_margins`. The theorem `s5_width128_circuits` verifies the same scores with 128 neurons and a positive gate somewhere for every neuron, by splitting the output weights. The theorem `five_balance_endpoints` verifies the exact mass bracket for all five point stabilizers. The theorem `four_parity_balance` verifies the exact balance and strict mixed-coset slack for the four-point-plus-parity circuit, covering both one-sided coset directions. The theorem `five_balanced_boost` proves existence of the balanced common five-point tilt with exponentiated boost in $(9/5,2)$. The theorem `four_parity_weights_eq_exp` identifies the four-point-plus-parity weights with the corresponding exponential law up to the normalizing factor. The theorem `s5_common_decay_classification` certifies both exact-boost width-128 circuits at the common decay, with unique correct classification on every input. The Lean width extension uses output splitting. The manuscript proves the balanced positive splits, local attraction, spectral key sets, and probability bounds. [Coset verification scope](../../Formal/COSET-SELECTION.md) · [Coset compilation and axiom report](../../Formal/verification-coset-selection.txt)

## Relationship to MAIS questions

- **O52.** The collapse threshold is independent of width and has order $1/p$ on odd cyclic groups. The limiting normalized count $N_\delta$ in the time-then-prime limit remains open. The strict bound for odd orders gives no uniform positive gap in the scaled threshold. [Pinned O52](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/open-problems/MAIS-O52.md)
- **O57.** The two explicit positive-mass events cover all decays at or above the critical threshold when the index-two subgroup is unique. They give the literal two-set conclusion in the stated $S_5$ regime. Both corresponding predictors converge to uniform. At $\lambda=5265/(84938\cdot120\sqrt2)$, both $\{\mathrm{std}\}$ and $\{\mathrm{sgn},\mathrm{std}\}$ occur with positive lower limiting probability together with eventual perfect top-1 on the entire table. At $\lambda=1/(100\cdot120\sqrt2)$, the two empirical candidate sets occur with positive lower limiting probability and the limiting top scores tie on 12 or 6 labels. These subcritical conclusions hold for every $\tau>0$, $0<\varepsilon\le1/20$, at width 128, and for every measurable selection of complete trajectories. Probability values and the complete limiting law remain open in this analysis. [Pinned O57](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/open-problems/MAIS-O57.md)

## Prior work and candidate contribution

Bach's variation-norm framework supplies the general dual viewpoint for positively homogeneous units. Morwani et al. characterize features through margin maximization, and He et al. study projected Fourier dynamics under a small-logit objective. The candidate additions here are the sharp finite-group bound and complete equality classification for the stated Euclidean-decay ReLU model, the critical power with a matching trajectory, and the monotone scaled cross-entropy argument for the two open spectral events. The coset construction gives explicit subcritical attraction basins, including two different accurate predictors at the same decay in the exact regularized Clarke model. These distinctions describe the scope of the manuscript. Literature priority has not been established.

- [Chughtai, Chan, and Nanda, ICML (2023)](https://proceedings.mlr.press/v202/chughtai23a.html)
- [Stander, Yu, Fan, and Biderman, ICML (2024)](https://proceedings.mlr.press/v235/stander24a.html) previously reverse-engineered subgroup and coset circuits in trained $S_5$ and $S_6$ networks.
- [Bach, JMLR (2017)](https://jmlr.org/papers/v18/14-546.html)
- [Morwani et al., ICLR (2024)](https://arxiv.org/abs/2311.07568)
- [He et al., version 3 (2026)](https://arxiv.org/abs/2606.02993v3)
- [Davis et al., stratifiable chain rule](https://arxiv.org/abs/1804.07795)

## AI assistance and evidence

Minrui Xu chose the research objectives, specified the scope of verification, and asked for distinct selected circuits that solve the task. OpenAI Codex agents developed the constructions and proofs, drafted the manuscript, and implemented the Lean formalization and exact checks. Separate Codex agents independently checked the arguments. Human proof review has not been recorded. [Author ORCID](https://orcid.org/0009-0004-9123-7093) · [A5 audit](../../A5-AUDIT.md) · [AI referee report](../../AUDIT-REFEREE.md) · [O57 proof audit](../../MAIS-O57/TASK-SELECTION-REVIEW.md)
