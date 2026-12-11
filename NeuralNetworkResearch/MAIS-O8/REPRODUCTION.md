# O8 review draft and reproduction

Fixed research input [a2bca20](https://github.com/nuodeng33/open-math-lean-studies/tree/a2bca20203a93a83f30b536eb70f1a681b87fa33/NeuralNetworkResearch/MAIS-O8). The local review sources are the files in this worktree or accompanying archive. The archive preserves the repository layout.

## Verification scope

The five audited declarations are `nextGate_le`, `nextReadout_lower`, `nextGate_invariant`, `nonpos_at_of_uniform_drop`, and `no_negative_live_survivor`. They concern the finite pure-mask and large-step algebra. The full-network logistic relation to the formulas, finite-time absolute continuity, null-basin argument, and Gaussian probability bounds are classical.

The [referee audit](REFEREE-AUDIT.md) maps the proof dependencies, tests, and open claims. The [review logs](review-logs/) contain the current replay outputs. Lean 4.24.0 and the mathlib package revisions are pinned in `NeuralNetworkResearch/Formal`. The named declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

## Lean

Run from `NeuralNetworkResearch/Formal` using the pinned toolchain.
On the review branch, default `lake build` includes `MAISO8`. The standalone archive builds its complete included Lean project with the same commands.

```sh
lake exe cache get
lake build
lake env lean --trust=0 MAISO8PureMask.lean
```

## Exact check and paper

Run from `NeuralNetworkResearch/MAIS-O8` with the required interpreters. Node and Python versions are recorded with the build evidence.

```sh
python -B verify_o8_selection.py
python -B verify_o8_sign_lock.py
python -B verify_readout_dominance.py
python -B verify_pure_mask.py
tectonic MAIS-O8.tex
```

The paper uses the established author and ORCID line, a References section, and an AI-assistance disclosure. The unposted progress text is in `MAIS-PROGRESS-DRAFT.md`.
