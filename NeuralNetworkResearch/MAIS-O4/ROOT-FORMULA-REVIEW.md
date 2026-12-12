# O4 mathematical audit, 12 December 2026

The [original O4 statement](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O4.md) asks for the two planar value functions, the closed-piece analyticity assertion, and the minimum coherence at the unconstrained loss. The answer below is a candidate for the scalar questions in ordered-root form. It uses exact comparisons on the real input field. The independent reviews reported here were performed by separate GPT-6.3 Astra contexts.

| Claim | What was checked |
| --- | --- |
| [Finite root formulas](FINITE-ROOT-FORMULA.md), parts (1) and (3) | Two reviews checked the single perturbation exponent and the signed compact ball, the product derivative before tying, agreement at clipping ties, pure-power reduction, counts over nonradical algebras, vertex-sign compression, specialization and the final first-root tests. One independently checked the dependence identity on oriented circuits of sizes two through nine. |
| [Optimizer recovery and phase partition](OPTIMIZER-AND-PHASE-CELLS.md) | A separate review checked the enlarged ball, the successive coordinate tests, inner and outer slack order, and the projection at coefficient drops and shared roots. The optimizer and cell descriptions are finite generators. No full phase table was expanded. |
| [Planar series](UNIFORM-PLANAR-SERIES.md), part (1) | A separate review integrated the own input first, checking the Bernstein coefficients for three through five stored columns. It checked unbiased common-shift rounding at both cap endpoints, the sign of the one-sided hinge bound and the resulting uniform quadratic error. The narrower support-dependent bound now explicitly retains diagonal rounding. |
| [Critical-cap series](CRITICAL-CAP-SERIES.md), part (3) | Independent check of rounding on the integer shell, the stationary linear term, possible disappearing columns, the tie tolerance and the algebraic multiplicity estimate. The finite lower bounds are effective. The asymptotic exponent has an input-dependent implicit constant. |
| [Failure of endpoint analyticity](FIXED-SPARSITY-NONANALYTIC-ENDPOINT.md), part (2) | The reviewer rechecked global localization, the block comparison, pair Hessian, unique scaled minimizer and the order of the two limits. The three cubic contributions divided by squared activation tend to $1/8,-1/48,-1/24$, summing to $1/16$. The nonzero coefficient excludes analytic extension of the last interval. [The first packing jump](SIMPLEX-JUMPS.md) handles continuity separately. |

## Reproduction

From the repository root with Python 3.12 and SymPy 1.14, run

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_finite_root_formula.py
python -B NeuralNetworkResearch/MAIS-O4/verify_uniform_planar_series.py
python -B NeuralNetworkResearch/MAIS-O4/verify_stationary_gram.py
python -B NeuralNetworkResearch/MAIS-O4/verify_planar_stationary_frontier.py
python -B NeuralNetworkResearch/MAIS-O4/verify_sparse_frontier.py
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_profile.py
python -B NeuralNetworkResearch/MAIS-O4/verify_first_cap_pair_crossing.py
~~~

All seven replays passed. The threshold replay uses small quotient algebras and a degree-nine first-cap face at $q=1/4$. The full trace matrices in the two planar cases have orders $25^8$ and $47^{14}$ in the general construction and were not formed. The analytic proofs supply the remaining implications. The [Lean log](review-logs/MAISO4Threshold-trust0.log) covers seven named conditional results, including the continuous Gram-residual test. The projection onto all scalar values and the analytic obstruction use classical proofs.

The two activation extensions in [the combined comparison](COMBINED-ROW-EFFICIENCY.md) and [the tied projector comparison](TIED-PROJECTOR-SLAB-Q979.md) were also rechecked. The lower extension used five slabs covering $[0.600,0.6025]$. For $[0.979,0.980]$ the radial derivative uses the squared scale-to-efficiency ratio, which was added before the replay. The shell and projected Hessian left no open cells. The [scalar comparison](TIED-SCALAR-NEAR.md) has a larger activation range and separate geometric hypotheses.
