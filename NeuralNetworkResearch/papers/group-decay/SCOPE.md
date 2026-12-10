# Claims, evidence, and research status

| Manuscript result | Source argument | Reproducer coverage |
| --- | --- | --- |
| Theorem 1, variational threshold, minimizers and global collapse | [Threshold derivation](../../MAIS-O52/EXACT-DECAY-THRESHOLD.md), sections 1 and 2 | General argument by convexity, scaling and Clarke radial identity |
| Theorem 1, universal bound and all equality cases | [Extremizer proof](../../MAIS-O52/EXTREMIZERS.md) | Enumerates all balanced product rectangles in $S_3$ and checks all four sign-witness phases in $S_3$ and $S_5$ |
| Proposition 3, odd cyclic lower bound | [Cyclic calculation](../../MAIS-O52/EXACT-DECAY-THRESHOLD.md), section 4 | Replays triangular counts and the squared constant for every odd order from 3 through 101 |
| Theorem 2, critical $t^{-1/2}$ rate and a trajectory with $\|\theta(t)\|\sim g\sqrt{2/t}$ | [Critical-rate proof](../../MAIS-O52/EXTREMIZERS.md) | Replays both gradients at rational softmax mean signs and checks the squared norm prefactor $(2\sqrt g)^2g/2=2g^2$ |
| Theorem 4, sign-only and empty key sets | [Scaled-loss argument](../../MAIS-O57/CRITICAL-SIGN-SELECTION.md) | General proof by the stratifiable chain rule, a monotone quotient, and compactness |

## Lean verification of parts of Theorem 1

The compiled module `MAIS.Decay` checks the following conclusions about the finite ReLU multiplication table:

- `network_correlation_eq_centered_logits` identifies the sum of neuron correlations with the centered correlation of the actual network logits. `network_bound_iff` establishes width independence of the admissible correlation bounds.
- `correlation_le_universal` and `network_correlation_le_universal` establish the universal bound for one neuron and for arbitrary finite width.
- `sign_character_values` checks the correlation and squared norm of the sign witness. `index_two_ratio_isGreatest` certifies that the universal bound is attained and is the exact maximal ratio at every positive finite width when the group has an index-two subgroup.
- `half_sets_cosets` recovers the common index-two subgroup from the half-size product sets. The manuscript derives the half-size equality hypotheses and classifies the neural extremizers.

General compact attainment, the cross-entropy threshold for minimizers, all Clarke flow and rate conclusions, and the spectral events use the manuscript proofs. [Formal scope](../../Formal/DECAY.md) · [Lean source](../../Formal/MAISDecay.lean) · [Successful build and axiom reports](../../Formal/verification-decay.txt)

## Relationship to MAIS questions

- **O52.** The collapse threshold is independent of width and has order $1/p$ on odd cyclic groups. The limiting normalized count $N_\delta$ in the time-then-prime limit remains open. The strict bound for odd orders gives no uniform positive gap in the scaled threshold. [Pinned O52](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/open-problems/MAIS-O52.md)
- **O57.** The two explicit positive-mass events cover all decays at or above the critical threshold when the index-two subgroup is unique. They give the literal two-set conclusion in the stated $S_5$ regime. Both corresponding predictors converge to uniform. Subcritical selection, the complete limiting law, probability values, and selection among successful circuits remain outside the scope of the manuscript. [Pinned O57](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/open-problems/MAIS-O57.md)

## Prior work and candidate contribution

Bach's variation-norm framework supplies the general dual viewpoint for positively homogeneous units. Morwani et al. characterize features through margin maximization, and He et al. study projected Fourier dynamics under a small-logit objective. The candidate additions here are the sharp finite-group bound and complete equality classification for the stated Euclidean-decay ReLU model, the critical power with a matching trajectory, and the monotone scaled cross-entropy argument for the two open spectral events. These distinctions describe the scope of the manuscript. Literature priority has not been established.

- [Bach, JMLR (2017)](https://jmlr.org/papers/v18/14-546.html)
- [Morwani et al., ICLR (2024)](https://arxiv.org/abs/2311.07568)
- [He et al., version 3 (2026)](https://arxiv.org/abs/2606.02993v3)
- [Davis et al., stratifiable chain rule](https://arxiv.org/abs/1804.07795)

## Authorship and evidence

OpenAI Codex prepared the manuscript and finite reproducer from AI-assisted Open Math Lab research notes. Separate AI readings are recorded in the [A5 audit](../../A5-AUDIT.md) and [AI referee report](../../AUDIT-REFEREE.md). The byline names a project research draft. Individual human authorship, human mathematical verification, external peer review and priority remain unestablished. The finite checks concern the identities in the table. The paper-level claims are classical mathematical arguments.

