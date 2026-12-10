# MAIS contribution and publication plan (draft; no external submissions)

As of 2026-12-10. This is a proposed organization, not a promise of acceptance or of publication.

Source instructions: [CONTRIBUTING](https://github.com/Math-for-AI-Safety/MAIS/blob/main/CONTRIBUTING.md), [solutions](https://github.com/Math-for-AI-Safety/MAIS/blob/main/contributing/solutions.md), [discussion/progress](https://github.com/Math-for-AI-Safety/MAIS/blob/main/contributing/discussion.md). One issue per problem; announce intended work early; post the relevant solution or partial result to the same issue; distinguish completed statements from partial progress. Disclose AI assistance and the human author's actual verification. The automated adversarial review is not journal peer review. Credit and any invitation to coauthor an agenda or paper depend on the current authors' assessment of substantial contribution.

## Paper-sized groups

1. A4: exact sparsity costs and feature-alignment tradeoffs in tied and untied ReLU toy models. O48 (literal answer and nondegenerate part 1), O49 (all-parameter refutation and improved bounds), O51 (local stability), O4 (semialgebraicity and discontinuity). Prioritize the short O48 and O49 proofs for independent re-derivation and literature search; retain the O4 stronger endpoint question and O51 global phase diagram as open.
2. A5: asymptotic representation selection and non-learning basins in group-operation networks. O5 (quadratic law existence and an explicit non-point-mass regime), O57 (literal two-set random selection; empty vs nonempty), O55 (literal purity counterexample), O52 (parameter contraction, not spectral count), O92 (finite mixed endpoints, not complete outcome law). Emphasize the shared proof mechanisms, avoid claiming six or nine fully solved problems, and distinguish degenerate literal results from the scientific question about successful learning.

A short standalone result may be posted first while a combined paper matures. Maintain a unique proof directory and issue number per question; one polished preprint may be cited from several issues, instead of separate nearly redundant papers. Deposit only after independent mathematical audit, author understanding, novelty search and provenance verification. Use pinned commits, reproducible scripts, exact Lean theorem statements where actually built, and paper versions. Never represent symbolic arithmetic replay as a complete Lean proof.

Suggested submission priority after audit: O48, O49, O5, O57; then connected partial results O4/O51 and O52/O55/O92. Check the registry and issue list again immediately before submission. No external issue, email or manuscript deposit is performed by this plan.
