# MAIS-O8 · Finite decisions in the coin-line ReLU model

Minrui Xu · [ORCID](https://orcid.org/0009-0004-9123-7093)

**Partial progress.** This paper concerns finite decisions at zero diversity and a positive-diversity freezing basin. A [separate companion paper](Parity/README.md) gives a counterexample to universal convergence at positive diversity. General classification remains open.

## Read and reproduce

- [Zenodo v1 (PDF, LaTeX and reproduction archive)](https://doi.org/10.5281/zenodo.25085779) · [MAIS discussion #72](https://github.com/Math-for-AI-Safety/MAIS/issues/72) · [Original problem](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O8.md).
- [Manuscript PDF](MAIS-O8.pdf) · [LaTeX source](MAIS-O8.tex) · [Reproduction guide](REPRODUCTION.md).
- [Referee audit](REFEREE-AUDIT.md) · [Verification logs](review-logs/) · [Lean source](../Formal/MAISO8PureMask.lean).
- [Fixed v1 source](https://github.com/nuodeng33/open-math-lean-studies/tree/fde381871660ed0894bd536c0b4bb95973741898/NeuralNetworkResearch/MAIS-O8) · [Fixed research input](https://github.com/nuodeng33/open-math-lean-studies/tree/a2bca20203a93a83f30b536eb70f1a681b87fa33/NeuralNetworkResearch/MAIS-O8).

## Scope

- At zero diversity, building on [O82](https://github.com/Math-for-AI-Safety/MAIS/issues/26) and [O83](https://github.com/Math-for-AI-Safety/MAIS/issues/25), the [finite-decision proof](ZERO-DIVERSITY-FINITE-DECISION.md) gives an almost-sure dichotomy and a terminating certified probability computation for effectively specified parameters. At positive diversity, the [pure-mask result](PURE-MASK-GRAM-AND-FINITE-FREEZING.md) establishes a finite-freezing basin with a probability bound.
- Lean checks the pure-mask and large-step algebra at the level of the named declarations in the reproduction guide. The almost-sure argument, Gaussian integration and full probability bounds are classical.
- This is AI-assisted research submitted for review, not a claim of complete resolution or independent human verification.
