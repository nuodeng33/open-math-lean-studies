# Weight decay and selection of accurate ReLU circuits on finite multiplication tables

Minrui Xu. [Public preprint v1](https://doi.org/10.5281/zenodo.25040669).
This reproduction package formalizes the five numbered results of the preprint. It does not settle the large-prime expected frequency-count problem in MAIS-O52, and it does not claim a general existence theorem for complete Clarke trajectories or measurable selections.

| Paper | Lean endpoint |
| --- | --- |
| Theorem 1: variational threshold, equality cases and collapse | MAIS.Decay.group_decay_threshold |
| Theorem 2: general critical-rate upper bound and sharp flow | MAIS.Decay.group_decay_critical_rate |
| Proposition 3: strict odd cyclic bounds and order | MAIS.Decay.odd_cyclic_threshold and MAIS.Decay.odd_cyclic_order |
| Theorem 4: separate empty and sign-only spectral events | MAIS.Decay.group_decay_selection |
| Theorem 5: the four concrete S₅ width-128 basins | MAIS.CosetSelection.group_decay_selection_s5 |

The final S₅ theorem uses the actual (3,2) Specht representation on the alternating tabloid span; the four basins give the paper's exact limiting margins or ties and probabilities. See the source files for hypotheses, including the claims quantified over complete Clarke solutions.

## Reproduce
Install elan (Lean/Lake), Git, Bash, sha256sum, and Python 3. Run **bash replay.sh** from this directory. The source file hashes and import order are recorded in sources.sha256. The dependency lock pins Lean 4.24.0 and Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7. Each Lean file is compiled with --trust=0 into a fresh local output directory. The replay checks the listed conclusion declarations for exactly propext, Classical.choice, and Quot.sound and rejects sorryAx. No prebuilt paper objects are included.

The three original modules MAISDecay, MAISDecayObjective, and MAISCosetSelection and the dependency files are unchanged from the public v1 archive. The other 62 modules add the formalized paper steps. Formalization and verification are AI-assisted, not human peer review.
