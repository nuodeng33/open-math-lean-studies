# Mathematics of neural networks — MAIS research track

Independent research module in the existing Open Mathematics with Lean 4 repository. Started 2026-12-10. This branch preserves the existing MF-25, Taylor32, collocation and ReLU expressivity work; it does not supersede any of those projects.

## Research ledger

The entries below are **AI-assisted candidate mathematical results**, with explicit arguments and reproducible algebra checks where supplied. They are not claims of acceptance by MAIS, priority, peer review or end-to-end Lean verification.

| Problem | Current candidate result | Remaining obligation |
| --- | --- | --- |
| [MAIS-O4](MAIS-O4/PROOF.md) | Semialgebraic value function; [exact plateau and simplex jumps in every bottleneck dimension](MAIS-O4/SIMPLEX-JUMPS.md) | Strong endpoint-analytic extension and complete frontiers |
| [MAIS-O5](MAIS-O5/PROOF.md) | Part (a) quadratic: limiting law exists, including zero parameter limits; explicit non-point-mass regime | ReLU zero-limit spectral observables, complete parameter-dependent law |
| [MAIS-O57](MAIS-O57/PROOF.md) | Candidate proof of literal two-set positive-probability selection, one empty and one nonempty; [extends to all subcritical decay](MAIS-O52/EXACT-DECAY-THRESHOLD.md#5-a5-selection-below-the-exact-threshold) | Independent audit; stronger two-successful-circuit version |
| [MAIS-O45](MAIS-O45/PROOF.md) | Explicit high-sparsity uniform recovery; literal part (2) transfer with d=1 | Full warm-up phase boundary and overcomplete transfer |
| [MAIS-O48](MAIS-O48/PROOF.md) | Part (1): exact zero impurity threshold for all stated dimensions and sparsities, quantitative upper bound; part (2): literal local-minimum construction, plus a stronger construction using active hidden units | External audit; clarify intended nondegeneracy of local minima |
| [MAIS-O49](MAIS-O49/PROOF.md) | Strict counterexample to the printed formula for **every** admissible dimension and sparsity, not merely one example; exact axis decomposition | Determine actual rank-one optima and recovery frontiers |
| [MAIS-O51](MAIS-O51/PROOF.md) | Exact local stability threshold of pure storage, and a finite global pure-storage guarantee | Complete global phase diagram and transition surfaces |
| [MAIS-O52](MAIS-O52/PROOF.md) | [Exact width-independent decay threshold](MAIS-O52/EXACT-DECAY-THRESHOLD.md), sharp for sign-character groups, with critical-boundary convergence and cyclic bounds | Relative normalized spectral count, which does not follow from collapse |
| [MAIS-O55](MAIS-O55/PROOF.md) | Candidate counterexample to purity part (a), and a positive-probability empty key set for ReLU part (b) | Selection law and independent audit |
| [MAIS-O92](MAIS-O92/PROOF.md) | Explicit open basin of active but non-learning finite endpoints, with exponential-in-p lower bound for its conditional Gaussian mass | Alignment probability and remaining outcome law |

Other queued problems: O50 (gradient-flow selection), O62 (exact network width; existing recorded progress by other contributors). No work on those is claimed here.

## Relation to the existing research

MF-25 asks about limited arithmetic resources; O49 and O62 ask about limited neural computational resources. O48 and O51 study the geometry of optimal representations; O52, O55 and O92 study training dynamics. These are related mathematical questions, not implications of one another.

## Reproduction and integrity

Run from this directory: `python verify_static.py` (SymPy required). The initial exact algebra identities were rechecked locally in the stage 3 replay. This is a check of explicitly stated identities and integrals, **not** an independent verification of every analytic argument. The A4/A5 extension rational constants can be checked with `python verify_agenda_extensions.py`. Run `python verify_stage3.py` for the actually executed stage 3 arithmetic replay, including earlier identities and the new recovery, simplex, and decay bounds. See [log](verify_stage3.log), [Codex handoff](HANDOFF-2026-12-10.md), and [publication plan](PUBLICATION-PLAN.md). The other arguments are classical proofs to be audited; Lean is not yet built for this module. No candidate is to be counted as externally accepted. Preserve the statements, provenance and counterexamples when improving them.

[MAIS registry](https://github.com/Math-for-AI-Safety/MAIS/tree/main/open-problems) · [Contribution policy](https://github.com/Math-for-AI-Safety/MAIS/blob/main/CONTRIBUTING.md)
