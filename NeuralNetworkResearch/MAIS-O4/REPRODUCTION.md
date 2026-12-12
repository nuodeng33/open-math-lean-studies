# O4 preprint v2 reproduction

Fixed research input [a66944f](https://github.com/nuodeng33/open-math-lean-studies/tree/a66944f0edbf405a16515122d64da64b7fe125c1/NeuralNetworkResearch/MAIS-O4). The local review sources are the files in this worktree or accompanying archive. The archive preserves the repository layout.

## Verification scope

The [root-formula audit](ROOT-FORMULA-REVIEW.md) covers the all-parameter construction. MAISO4Threshold adds seven named checks of conditional compactness and threshold arguments, including the Gram residual equivalence. The algebraic construction, trace count, series and endpoint analysis are classical. The general matrices were not expanded. The archive includes the local module closure for this paper.

`frontier_eq_below_first_cap` and `frontier_lt_at_first_cap` verify the first-cap claims in the original tied model. `corank_one_stress` verifies the algebraic stress identity once its premises hold. `dense_four_gap` uses the actual sparse-uniform product law and the stated dense loss premises. Those dense premises, the model's stationarity calculus, the phase selectors, and the endpoint expansion are established by classical arguments and selected certificates as detailed in the audit.

The [referee audit](REFEREE-AUDIT.md) maps the proof dependencies, tests, and open claims. The [review logs](review-logs/) contain the current replay outputs. Lean 4.24.0 and the mathlib package revisions are pinned in `NeuralNetworkResearch/Formal`. The named declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

## Lean

Run from `NeuralNetworkResearch/Formal` using the pinned toolchain.

```sh
lake exe cache get
lake build
lake env lean --trust=0 MAISO4Threshold.lean
lake env lean --trust=0 MAISO4FirstCap.lean
lake env lean --trust=0 MAISO4RowEfficiency.lean
lake env lean --trust=0 MAISO4SimplexEncoder.lean
lake env lean --trust=0 MAISO4Continuation.lean
lake env lean --trust=0 MAISSparseUniform.lean
lake env lean --trust=0 MAISO4DenseTransfer.lean
```

## Exact check and paper

Run from `NeuralNetworkResearch/MAIS-O4` with the required interpreters. The O4 stationary and comparison scripts use Python 3.12 and SymPy 1.14.0. Use Node.js 24 for the interval check.

```sh
python -B verify_finite_root_formula.py
python -B verify_uniform_planar_series.py
python -B verify_sparse_frontier.py
python -B verify_equilateral_profile.py
python -B verify_stationary_gram.py
python -B verify_dense_circuit.py
python -B verify_planar_stationary_frontier.py
python -B verify_first_cap_pair_crossing.py
node verify_dense_second_cap.cjs
tectonic MAIS-O4.tex
```

The paper uses the established author and ORCID line, a References section, and an AI-assistance disclosure.
