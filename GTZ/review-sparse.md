# RA-18 independent AI source review — weighted sparse reduction

The automated review found no discrepancy between the real RA-18 problem and the global equivalences in the seven reviewed modules. This is a reduction. The universal sparse test remains to be decided.

A separate Codex agent compared the [RA-18 statement](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/8fe53be9731b46f63a1484d7f9d60aeb95dd962a/randomized-and-low-rank-approximation/RA-18/README.md) with RA18.Model and reviewed WeightModel, WeightCopies, WeightEquiv, SparseSupport, SparseModel, SparseEquiv and SparseStrict. This was a read-only mathematical and statement review, without compiling or replaying the repository. The review covers these seven modules only. No external human review is claimed.

* Model uses the Euclidean operator norm and explicitly requires a nonzero determinant. The order of quantifiers is preserved. A single set of exactly $r$ indices must work for all input vectors.
* Uniform weights $1/n$ on an isometry recover the precise squared norm threshold $n$. Conversely, whitening a full-column matrix preserves row coincidences. For a strict budget, integer repetitions dominate each prescribed weight as a fraction of the total repetitions, with more than $r$ total labels. An invertible block cannot select two copies of the same row. A common scale strictly below one would preserve all finitely many losing witnesses, closing the unit-budget case.
* The reduction preserves the full weighted covariance via unordered coordinate products, including all diagonal coordinates. Orienting a linear dependence by its coefficient sum and subtracting the minimum positive ratio removes a term without increasing total mass. Positivity of the original weights and input injectivity preserve injectivity on the reduced support. At cardinality $r$, selecting the entire support works. Otherwise the independent outer products leave only $r<N\le r(r+1)/2$ labels. Lifting back retains distinct original labels.
* The strict variant requires both mass below one and a nonzero input in the strict inequality. The normalization argument uses full column rank for strict positivity on nonzero directions. It gives no strict improvement of the constant at mass exactly one.

The bound on $N$ refers to the weighted representation. Expanding it back to a uniform isometry can require arbitrarily many repetitions. This gives no fixed-size cutoff for unweighted RA-18 and no standalone proof of the unrestricted conjecture.

The SHA-256 prefixes in review order were 810F27F23353, 8DBDE9DD469A, BCF8F8600E1C, 26F03FB5442B, 34B6EC727523, ACE17E8D7964 and 69A87E8FE922.
