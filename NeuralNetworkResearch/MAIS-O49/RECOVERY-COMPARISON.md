# Two calibration counterexamples and the one-axis recovery frontier

Use q=1−S, μ=q/2 and v=q(1+3S)/12. This note uses the agenda's injective **signed** feature-to-dictionary matching requirement and coefficients constrained to be nonnegative. [A4 definitions and Problem 5.9](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/agendas/A4/MAIS-A4.tex#L121-L141) · [O49 registry](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/open-problems/MAIS-O49.md)

## An opposite pair alone beats both proposed strategies

1. Take W=(1/√2,−1/√2), b=(μ,μ). Its affine outputs are the orthogonal projection through (μ,μ) onto direction (1,−1). The pre-clipping loss is exactly v. When X=0 and Y>q, clipping saves (Y−q)²/4, and the symmetric event provides the same gain in the other coordinate. Each event contributes Sq∫_q¹(y−q)²/4 dy=qS⁴/12 to the expected saving. Thus the pair costs at most v−qS⁴/6<v for every 0<S<1.
2. The unit antipodes, t=1 and b=0, have loss q²/3. For W=(√t,−√t) with zero biases the derivative at t=1 is −q²/6. It follows that a slight increase in scale strictly reduces this loss at each S; [the full square completion](PROOF.md) gives the quantitative improvement.

Taking the better of these two realizations and stacking n copies on disjoint axes, with means for the m−2n remaining coordinates, refutes both branches and their proposed minimum for every allowed triple. The best balanced pair [can be evaluated exactly](BALANCED-PAIR.md). The older positive-weight perturbation in the main proof also agrees with this conclusion: dominated convergence is valid because the divided output error is uniformly bounded; the per-feature second-order coefficient in that proof reproduces the stated sign. The clipped opposite projection removes the need for a perturbative argument against pure storage.

## One-dimensional recovery classification

Assume n=1, d≥1, α>0 and 0≤ε<1. For W=(w₁,…,w_m), write w⁺=Σ max(w_i,0) and w⁻=Σ max(−w_i,0). A stored sign is a sign occurring among the nonzero w_i. The exact recovery criterion requires all three conditions below.

* Each sign occurs on at most one feature.
* The number of stored signs is at most d.
* The corresponding w⁺ or w⁻ is strictly larger than α/2 for each stored sign.

For the proof, any scalar dictionary has entries in [−1,1]. Let M_+, M_- be the largest available positive and negative magnitudes, using zero for an absent sign. For h of sign s the best gain over the zero code is (|h|−α/(2M_s))₊², or zero at M_s=0. A representation with amplitude u≥0 along s costs at least u/M_s in coefficient sum, attained by the largest matching atom. A representation of the opposite sign gives no gain. Improvement is pointwise maximal when M_s=1; if the essential supremum of |h| on that sign exceeds α/2, dropping the maximum below one strictly reduces the expected gain. The one-sided essential suprema are w⁺,w⁻, since all subsets of the cube interior have positive probability when they have positive volume. If d suffices there is a maximizing dictionary with exactly one matching unit atom per stored and detectable sign and zeros elsewhere; every optimizer must include that unit atom for each such sign. If a stored sign is subthreshold an optimizer may omit that atom entirely. If d cannot fit the stored signs, injective signed matching is impossible. Finally even if there are repeated stored columns of one sign, an optimizer can always keep only one atom of each sign it uses (the largest magnitude) and replace all duplicates by zeros. This violates injectivity for the repeated features. These observations include W=0, which is vacuously recovered.

## Exact comparison on a range of interpreter settings

Fix n=1, m≥2, d≥2, 0<α≤√2 and 0≤ε<1. For any S∈(0,1) and 0≤c<1,
$$
Q^{\rm rec}(1)<P^{\rm rec}(c)=(m-1)v .
$$
Indeed coherence below one permits at most one stored scalar column. Every omitted feature costs at least v by independence; the unit pure model attains (m−1)v and satisfies recovery as α<2. The opposite projection above is recoverable when α<√2 by the classification, and is strictly better. At α=√2 increase both weight magnitudes a sufficiently small amount above 1/√2: continuity preserves the strict loss improvement and makes both signs detectable. When c=1 the two feasible classes coincide. When d=1 injectivity excludes the second stored column, so Qrec(1)=Prec(c) in one dimension for every c∈[0,1], including arbitrary α. These cases leave the general higher-dimensional recovery comparison open.

## Precedence and open obligations

Checked 2026-12-10. [Elhage et al. and McGrath's appended analysis](https://transformer-circuits.pub/2022/toy_model/index.html) discuss one-axis candidate phases and solve the **bias-free** two-feature loss surface. The zero-bias restrictions are prior context for the scaling counterexample. [Chen et al.](https://arxiv.org/abs/2310.06301) analyze a toy model with input data sampled along axes. Neither source here establishes our arbitrary-bias balanced calculation or the high-sparsity global theorem for independent mixture coordinates. The upstream [exact-ID issue search](https://github.com/Math-for-AI-Safety/MAIS/issues?q=is%3Aissue+%22MAIS-O49%22) returned zero issues on the check date. These searches do not establish priority. The proofs are AI-assisted candidate results for human review.
