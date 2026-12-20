# O8 Finite Decisions: staged Palomar preflight

Private staging draft; not submitted or preflighted. Mathematical source:
Minrui Xu, *Finite decisions in the coin-line ReLU model*,
https://doi.org/10.5281/zenodo.25085779. Corresponding problem contribution:
https://github.com/Math-for-AI-Safety/MAIS/issues/72.
Earlier 98-source formalization: https://github.com/nuodeng33/open-math-lean-studies/tree/2947db182af32c601b7e6027716aa203036a8cd2/NeuralNetworkResearch/release/lean-2026-12-16/mais-o8-finite-decisions.

Only the 23 original verification endpoints exported by Paper are claimed.
Exclude the separate O8 Parity paper, the unrestricted positive-diversity
limit, and numerical supplement tables beyond the named certified event.
The probability algorithm is formalized with a positive tolerance.
The fixed-model two-way decision and the stated sufficient conditional
single-live results are not an unconditional classifier for every run.

Ported to Lean 4.37.0-rc1 and Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8.
Import graph audit: Paper reaches all 98 local original modules.
The independent Challenge does not enter the Paper import graph.
23 printed target types agreed byte-for-byte in the local comparison,
which is weaker than official cross-environment Comparator validation.
No claim that the official full reusable workflow has run or passed.
