# O1 review draft and reproduction

Fixed research input [e19b0e2](https://github.com/nuodeng33/open-math-lean-studies/tree/e19b0e24ecdddc822d9c1a18f369cee0b9bf2673/LogicResearch/MAIS-O1). The local review sources are the files in this worktree or accompanying archive. The archive preserves the repository layout.

## Verification scope

The four audited declarations are `frontier_mono`, `strict_rise_has_entry`, `strict_rise_count_le`, and `exists_flat_interval`. The finite maximum is defined in Lean. The PA fixed point, self-code proof, exponential abundance and the conditional reflection hypothesis are the classical layers described by the manuscript and referee audit.

The [referee audit](REFEREE-AUDIT.md) maps the proof dependencies, tests, and open claims. The [review logs](review-logs/) contain the current replay outputs. Lean 4.24.0 and the mathlib package revisions are pinned in `NeuralNetworkResearch/Formal`. The named declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

## Lean

Run from `NeuralNetworkResearch/Formal` using the pinned toolchain.

```sh
lake exe cache get
lake env lean --trust=0 ../../LogicResearch/MAIS-O1/MAISO1Staircases.lean
```

## Exact check and paper

Run from `LogicResearch/MAIS-O1` with the required interpreters. The O4 stationary and comparison scripts use Python 3.12 and SymPy 1.14.0. Node and Python versions are recorded with the build evidence.

```sh
node verify_sparse_event_routing.js
node verify_signed_absorption.js
node verify_compressed_recognition.js
node verify_block_satisfaction.js
python -B verify_paid_names.py
tectonic MAIS-O1.tex
```

The paper uses the established author and ORCID line, a References section, and an AI-assistance disclosure. The unposted progress text is in `MAIS-PROGRESS-DRAFT.md`.
