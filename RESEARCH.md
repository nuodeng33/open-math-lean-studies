# Research scope and prior work

## Active research order

Updated 30 November 2026 (Asia/Shanghai). The register contains **11 targets**. The original eight retain their numbers. **No. 3 is the sole active mathematical target.** Finishing No. 3 means deciding the real same-degree density question at degree 32, the last alternative left by the checked theorem. After No. 3, complete Nos. 1 and 2, then the three Wolfram Rule 30 problems, then Nos. 4–8. Their placement in the queue does not imply a current proof or prize application.

| Sequence | Stable ID | Target | Start condition |
| --- | --- | --- | --- |
| 1 | 3 | Real six-product polynomial coverage (MF-25) | Active |
| 2–3 | 1, 2 | Arbitrary four-node collocation (IE-28) and the unrestricted seven-input integer ReLU multiplier | Complete No. 3 |
| 4 | R30-1 | Starting from one black cell, does the center column ever become periodic? The quantifiers allow every positive period and every onset time. | Complete both Nos. 1 and 2 |
| 5 | R30-2 | Starting from the same single seed, does the fraction of black cells in the first n values of the center column converge to one half? | After R30-1 |
| 6 | R30-3 | What computational effort is required for the nth center cell? Match the model to the sponsor's formulation before formalizing a lower bound or algorithm. | After R30-2 |
| 7–11 | 4, 5, 6, 7, 8 | Rational joint spectral radius, bounded continuous Skolem, random-sign permanent, classical OMv, and periodic flow around a cylinder | Complete all three Rule 30 problems |

### Publishing the six-product result

The GitHub draft gives a refutation of the real clause of Jarlebring and
Lorentzon's Conjecture 5.2 for the closure of all outputs. It leaves the
MF-25 same-degree decision open. The public version includes the LaTeX source,
PDF and Lean theorem. A reviewer can enter `MatrixFormal` and run
`lake build MatrixCertificates.Degree31AmbientClosure` with the pinned
toolchain. [Draft](MultiplicationBudget/degree30/manuscript.pdf) · [LaTeX source](MultiplicationBudget/degree30/manuscript.tex) · [Formal theorem](MatrixFormal/MatrixCertificates/Degree31AmbientClosure.lean)

For an arXiv preprint, the submitting author should review the proofs, set
the byline and supply the LaTeX source, title, abstract, subject category
and license through a registered account. Endorsement can be required for
a new author or category. The manuscript has no external figure files.
[arXiv submission instructions](https://info.arxiv.org/help/submit/index.html) · [Endorsement](https://info.arxiv.org/help/endorsement.html)

For a SIAM journal submission, the human authors must be able to defend
the work. SIAM requires disclosure of AI use in the acknowledgements or
declarations and a statement accepting responsibility for the content.
The current draft retains a byline for author review. [SIAM editorial policy](https://epubs.siam.org/artificial-intelligence)

As of 30 November 2026, the primary sources reviewed for this particular
conjecture identify no fixed cash award or claim procedure. The Rule 30
awards below apply to different statements. [Published conjecture](https://epubs.siam.org/doi/10.1137/25M1779036) · [MF-25 catalog entry](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/3de4136c98c213ce2ee322256b305e85d37c1d92/matrix-functions-and-stability/MF-25/README.md)

### Rule 30 prize and verification rules

Wolfram offers **US$10,000 for each complete problem**. The public submissions dashboard showed zero entries tagged **Prize Claimed** when checked. This tag denotes committee acceptance. The first complete correct solution received by Wolfram takes priority under the rules. A proof for period two alone is a partial result on R30-1. [Prize terms](https://rule30prize.org/) · [Official submissions and award tags](https://www.wolframcloud.com/obj/rule-30-prize/Agents/submissions)

Use the sponsor's Lean statements and checker for R30-1 and R30-2. For R30-3 the kit distinguishes several complexity formulations and currently routes formal submissions through the partial-result checker; the committee assesses the computation model and the claim. Existing submissions and Lean code are prior work to check before starting. Recheck the prize and pending-claim status at that time. [Official Lean kit](https://github.com/WolframInstitute/Rule30PrizeKit) · [Submission instructions](https://www.wolframcloud.com/obj/rule-30-prize/Agents/)

## Original eight problem statements

The entries below describe the initial literature audit on 29 November 2026. The ongoing proof record is maintained in [FRONTIERS.md](FRONTIERS.md).

| Target | Full mathematical question | Prior work and current scope |
| --- | --- | --- |
| Four-stage collocation (IE-28) | For every four distinct positive nodes, does some positive diagonal give a nilpotent stiff-limit iteration matrix? | Holden obtained local certificates, low-dimensional results and special families. The present target is the compact family of nodes `(q³,q²,q,1)` with `1/3 ≤ q ≤ 1/2`. [Catalog and references](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/3de4136c98c213ce2ee322256b305e85d37c1d92/linear-systems-and-elimination/IE-28/README.md) |
| Integer two-hidden-layer ReLU networks | Is twice the maximum of seven real inputs representable using integer parameters? | Cheng gives a sixfold construction and rules out some dictionaries. The present experiment studies a precisely defined class of anchored comparison gates. [Preprint](https://arxiv.org/abs/2611.27018) |
| Six-product polynomial evaluation (MF-25) | Is the largest real same-degree approximation coverage degree 30 at six nonscalar products? | Published catalog bounds are 24 and 32. Complex ambient closure defines a different target. [Catalog](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/3de4136c98c213ce2ee322256b305e85d37c1d92/matrix-functions-and-stability/MF-25/README.md) |
| Joint spectral radius (MF-04) | Is every finite nonnegative rational matrix family spectrally maximizing at some finite word? | Equivalent formulation via binary pairs, with the three-dimensional binary case covered. [Catalog](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/3de4136c98c213ce2ee322256b305e85d37c1d92/matrix-functions-and-stability/MF-04/README.md) |
| Bounded continuous Skolem (MF-20) | Does a total decision algorithm detect zero hitting on a bounded rational interval for arbitrary algebraic-real linear-system data? | The full bounded problem has a Schanuel-conditional decidability result. [ICALP paper](https://doi.org/10.4230/LIPIcs.ICALP.2016.100) |
| Rademacher permanent (RA-16) | Does the nth root of the probability of a zero permanent converge to zero? | An exponential upper bound with a fixed decay constant is known. [Original bound](https://arxiv.org/abs/2509.22577) |
| Classical online Boolean matrix-vector multiplication | Does bounded-error online multiplication admit truly subcubic total runtime? | The sponsor lists €500 for the plain conjecture, expiring in 2028. [Sponsor](https://sites.google.com/site/dannanongkai/open) |
| Periodic flow around a cylinder | Does the specified two-dimensional flow admit a nonconstant time-periodic solution in the stated Reynolds-number regime? | The sponsor describes a US$1,000 prize for publication of the requested result. [Sponsor's statement](https://people.cs.uchicago.edu/~ridg/prizes/strouhalprize.pdf) |

Neither of the original first-round targets (Nos. 1 and 2) has a confirmed fixed cash prize. No prize or journal submission has been made. AI assistance was used in deriving the results, generating code and drafting the notes.
