# O4 review draft and reproduction

Fixed research input [a66fc58](https://github.com/nuodeng33/open-math-lean-studies/tree/a66fc58f0a774f5cc12f9c29e8ca29f12d62b683/NeuralNetworkResearch/MAIS-O4). The local review sources are the files in this worktree or accompanying archive. The archive preserves the repository layout.

## Verification scope

`frontier_eq_below_first_cap` and `frontier_lt_at_first_cap` verify the first-cap claims in the original tied model. `corank_one_stress` verifies the algebraic stress identity once its premises hold. `dense_four_gap` uses the actual sparse-uniform product law and the stated dense loss premises. Those dense premises, the model's stationarity calculus, the phase selectors, and the endpoint expansion are established by classical arguments and selected certificates as detailed in the audit.

The [referee audit](REFEREE-AUDIT.md) maps the proof dependencies, tests, and open claims. The [review logs](review-logs/) contain the current replay outputs. Lean 4.24.0 and the mathlib package revisions are pinned in `NeuralNetworkResearch/Formal`. The named declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

## Lean

Run from `NeuralNetworkResearch/Formal` using the pinned toolchain.

```sh
lake exe cache get
lake build MAISO4FirstCap MAISO4RowEfficiency MAISO4SimplexEncoder MAISO4Continuation MAISO4DenseTransfer
lake env lean --trust=0 MAISO4FirstCap.lean
lake env lean --trust=0 MAISO4RowEfficiency.lean
lake env lean --trust=0 MAISO4SimplexEncoder.lean
lake env lean --trust=0 MAISO4Continuation.lean
lake env lean --trust=0 MAISSparseUniform.lean
lake env lean --trust=0 MAISO4DenseTransfer.lean
```

## Exact check and paper

Run from `NeuralNetworkResearch/MAIS-O4` with the required interpreters. The O4 stationary and comparison scripts use Python 3.12 and SymPy 1.14.0. Node and Python versions are recorded with the build evidence.

```sh
python -B verify_stationary_gram.py
python -B verify_dense_circuit.py
python -B verify_planar_stationary_frontier.py
python -B verify_first_cap_pair_crossing.py
node verify_dense_second_cap.cjs
tectonic MAIS-O4.tex
```

The paper uses the established author and ORCID line, a References section, and an AI-assistance disclosure. The unposted progress text is in `MAIS-PROGRESS-DRAFT.md`.
