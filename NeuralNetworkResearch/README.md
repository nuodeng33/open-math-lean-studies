# Mathematics of neural networks — MAIS research track

Independent research module in the existing Open Mathematics with Lean 4 repository. Started 2026-12-10. This branch preserves the existing MF-25, Taylor32, collocation and ReLU expressivity work; it does not supersede any of those projects.

## Published preprints

Minrui Xu published three neural-network preprints on 10 December 2026. For the exact reviewed files cite [A4 v1](https://doi.org/10.5281/zenodo.25040600), [A5 circuit preprint v1](https://doi.org/10.5281/zenodo.25040669), or [O5 selection law v1](https://doi.org/10.5281/zenodo.25053990). The [A4 series](https://doi.org/10.5281/zenodo.25040599), [A5 series](https://doi.org/10.5281/zenodo.25040668), and [O5 series](https://doi.org/10.5281/zenodo.25053989) track all versions. [Paper index and citations](papers/README.md) · [public-file verification](release/zenodo-publications.json).

## Current audited work

Start with the [A4 ledger](A4-AUDIT.md), [A5 ledger](A5-AUDIT.md), [independent referee report](AUDIT-REFEREE.md), and [paper and publication decisions](PUBLICATION-DECISIONS.md). The two English research manuscripts and Chinese guides are filed by mathematical contribution: [clipped projections](papers/clipped-projections/clipped-projections.pdf) · [A4 guide](papers/clipped-projections/READING-GUIDE-zh.md) · [finite-group decay](papers/group-decay/group-decay.pdf) · [A5 guide](papers/group-decay/READING-GUIDE.zh-CN.md). The [Lean package](Formal/README.md) states the formal coverage. Public MAIS threads are listed in the corresponding ledgers.

The [O6 research record](MAIS-O6/README.md) contains a high-width refutation of the stated conjecture, a strict width-nine volume bound, and the remaining single-frequency comparison at width nine.

## Historical ledger at e113c70

The entries below are **AI-assisted candidate mathematical results**, with explicit arguments and reproducible algebra checks where supplied. They are not claims of acceptance by MAIS, priority, peer review or end-to-end Lean verification.

| Problem | Current candidate result | Remaining obligation |
| --- | --- | --- |
| [MAIS-O44](MAIS-O44/PROOF.md) | Attainment for every positive penalty, exact all-minimizer orthogonal tail and nonempty small-penalty improvement regime | Intermediate coherence comparison, complete map |
| [MAIS-O50](MAIS-O44/PROOF.md#4-consequence-for-training-dynamics-o50) | Low-energy Clarke convergence; positive-probability convergence for m=n+1 | Full probability laws and monotonicity |
| [MAIS-O4](MAIS-O4/PROOF.md) | [All-parameter root formulas for (1) and (3)](MAIS-O4/FINITE-ROOT-FORMULA.md), [fixed-sparsity counterexample to part (2)](MAIS-O4/FIXED-SPARSITY-NONANALYTIC-ENDPOINT.md), [exact high-sparsity three-feature frontier for every cap](MAIS-O4/UNIFORM-THREE-FEATURE-FRONTIER.md), [the four-line cap branch](MAIS-O4/EXACT-FOUR-LINE-CAP.md), [the certified four-line angular transition](MAIS-O4/LOCAL-FOUR-LINE-SWITCH.md), and [the exact high-sparsity five-feature frontier for every cap](MAIS-O4/HIGH-SPARSITY-FIVE-FEATURE-FRONTIER.md) | Full-size table evaluation and simpler phase formulas |
| [MAIS-O5](MAIS-O5/PROOF.md) | Part (a) quadratic: limiting law exists; [supercritical ReLU projective convergence](MAIS-O5/PROJECTIVE-SUPERCRITICAL.md) and nonzero-limit-logit spectral convergence | ReLU zero-limit spectral observables, complete parameter-dependent law |
| [MAIS-O57](MAIS-O57/PROOF.md) | Candidate proof of literal two-set positive-probability selection, one empty and one nonempty; extends to all [subcritical](MAIS-O52/EXACT-DECAY-THRESHOLD.md#5-a5-selection-below-the-exact-threshold) and [supercritical](MAIS-O5/PROJECTIVE-SUPERCRITICAL.md#3-positive-correlation-survives-on-an-open-small-initialization-basin) decay | Independent audit; stronger two-successful-circuit version |
| [MAIS-O45](MAIS-O45/PROOF.md) | Explicit high-sparsity uniform recovery; literal part (2) transfer with d=1 and [arbitrary n>=2, d=n](MAIS-O45/DIMENSION-GENERAL-TRANSFER.md) | Full warm-up phase boundary and overcomplete transfer |
| [MAIS-O48](MAIS-O48/PROOF.md) | Part (1): exact zero impurity threshold for all stated dimensions and sparsities, quantitative upper bound; part (2): literal local-minimum construction, plus a stronger construction using active hidden units | External audit; clarify intended nondegeneracy of local minima |
| [MAIS-O49](MAIS-O49/PROOF.md) | Strict counterexample to the printed formula for **every** admissible dimension and sparsity, not merely one example; exact axis decomposition | Determine actual rank-one optima and recovery frontiers |
| [MAIS-O51](MAIS-O51/PROOF.md) | Exact local stability threshold of pure storage, and a finite global pure-storage guarantee | Complete global phase diagram and transition surfaces |
| [MAIS-O52](MAIS-O52/PROOF.md) | [Exact width-independent decay threshold](MAIS-O52/EXACT-DECAY-THRESHOLD.md), sharp for sign-character groups, with critical-boundary convergence and cyclic bounds | Relative normalized spectral count, which does not follow from collapse |
| [MAIS-O55](MAIS-O55/PROOF.md) | Candidate counterexample to purity part (a), and a positive-probability empty key set for ReLU part (b) | Selection law and independent audit |
| [MAIS-O92](MAIS-O92/PROOF.md) | Explicit open basin of active but non-learning finite endpoints; [explicit scale-dependent death probability lower bound](MAIS-O92/DEATH-PROBABILITY.md) for earlier one-gate mechanism | Alignment probability and remaining outcome law |

Other queued problem: O62 (exact network width; existing recorded progress by other contributors). No work on those is claimed here.

## Relation to the existing research

MF-25 asks about limited arithmetic resources; O49 and O62 ask about limited neural computational resources. O48 and O51 study the geometry of optimal representations; O52, O55 and O92 study training dynamics. These are related mathematical questions, not implications of one another.

## Stage 4 reproduction and integrity (historical)

Run from this directory: `python verify_static.py` (SymPy required). The initial exact algebra identities were rechecked locally in the stage 3 replay. This is a check of explicitly stated identities and integrals, **not** an independent verification of every analytic argument. The A4/A5 extension rational constants can be checked with `python verify_agenda_extensions.py`. Run `python verify_stage3.py` for the actually executed stage 3 arithmetic replay, including earlier identities and the new recovery, simplex, and decay bounds. See [stage 3 log](verify_stage3.log), [stage 4 exact arithmetic log](verify_stage4.log), [stage 4 handoff](HANDOFF-STAGE4.md), and [publication plan](PUBLICATION-PLAN.md). The other arguments are classical proofs to be audited; Lean is not yet built for this module. No candidate is to be counted as externally accepted. Preserve the statements, provenance and counterexamples when improving them.

[MAIS registry](https://github.com/Math-for-AI-Safety/MAIS/tree/main/open-problems) · [Contribution policy](https://github.com/Math-for-AI-Safety/MAIS/blob/main/CONTRIBUTING.md)
