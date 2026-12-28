# Open mathematics with Lean 4

Minrui Xu · [ORCID 0009-0004-9123-7093](https://orcid.org/0009-0004-9123-7093)

AI-assisted mathematical research, with versioned manuscripts, Lean certificates, exact-arithmetic replays, and explicit verification scope.

## Selected results

The following results are recorded in the [OpenProblemsInNLA resolution register](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/RESOLVED.md). Status labels reflect the catalog as of **28 December 2026**.

| Problem | Catalog status | Main result | Evidence |
| --- | --- | --- | --- |
| **[TR-10](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/tensor-computations/TR-10/README.md)** · Border Comon's conjecture | **Lean verified · negative resolution** | Rational symmetric cubics in every dimension $m\ge9215$ have ordinary complex border rank $m$ and strictly larger symmetric border rank. This refutes the conjecture, including its minimal-border-rank specialization. | [Preprint](https://doi.org/10.5281/zenodo.25659580) · [Pinned Lean proof](https://github.com/nuodeng33/open-math-lean-studies/blob/5426d63df8a6c18c9a47e2b3f93296ef161102e6/TensorFrontiers/Lean/TensorFrontiers/TR10/Entrywise.lean) |
| **[MF-01](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-01/README.md)** · Sign approximation under a multiplication budget | **Lean verified · resolution** | Explicit matching bounds for every budget and gap, with a ratio tending to one uniformly in the gap. | [Preprint](https://doi.org/10.5281/zenodo.25578438) · [Independent catalog replay](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/reviews/2026-12-28-xu-wang/README.md#mf-01) |
| **[IE-28](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/linear-systems-and-elimination/IE-28/README.md)** · Positive diagonal preconditioning with a nilpotent stiff limit | **Lean verified · negative resolution** | For every stage count $s\ge12$, a nonempty relatively open set of normalized positive collocation nodes admits a uniform positive lower bound on the stiff-limit spectral radius over all positive real diagonal preconditioners. The smallest failing stage remains open. | [Preprint v2](https://doi.org/10.5281/zenodo.25295487) · [Merged PR #457](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/457) · [101-module trust-zero replay](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/49884408109) |
| **[TR-19](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/tensor-computations/TR-19/README.md)** · Exact best rank-one approximation ratios | **Solution claimed** | Candidate exact algebraic rule for all real tensor formats in the question, including attainment of the sharp constant. Statement correspondence and author-reported verification were reviewed. Independent kernel replay is pending. | [Preprint](https://doi.org/10.5281/zenodo.25659620) · [Pinned Lean package](https://github.com/nuodeng33/open-math-lean-studies/tree/5a64c8609e4ea1d3e6c877152539b670daa7e941/TensorFrontiers) |
| **[MF-25](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md)** · Polynomial evaluation with a multiplication budget | **Partially resolved** | Joint work with Zemao Wang gives the sharp asymptotic deficit $m^2-d(m)\sim m^2/\log_2 m$ and $d(6)\in\{30,32\}$, $d(7)\in\{42,44\}$, $d(8)\in\{55,56\}$. The three remaining real same-degree density decisions are open. | [Monograph, second edition](https://doi.org/10.5281/zenodo.25709230) · [Catalog review](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/reviews/2026-12-28-xu-wang/README.md#mf-25) |

Catalog recognition and kernel verification have the scopes specified in the linked records. Journal peer review is not asserted.

## External recognition

- **IE-28 — external statement source registration.** The catalog checked correspondence with the original 1997 collocation conjecture and reviewed the public kernel replay. This repository is registered with a pinned commit and Lean theorem entry point in the [official statement inventory](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/tools/statement_inventory.py).
- **MF-25 — degree-30 theorem cited in Wolfram MathWorld.** The [Horner's Rule entry](https://mathworld.wolfram.com/HornersRule.html) cites the exact six-product cost theorem in its main text. This is a reference-work citation, not journal peer review or resolution of the remaining degree-32 density question.
- **MAIS — external research interaction.** [Issue #77](https://github.com/Math-for-AI-Safety/MAIS/issues/77) cites the [O2 preprint](https://doi.org/10.5281/zenodo.25079604) as prior work; [#76](https://github.com/Math-for-AI-Safety/MAIS/issues/76) discusses connections with O6. These are research interactions, not editorial acceptance.

## Research at a glance

| Research track | Current results and evidence |
| --- | --- |
| **Collocation and preconditioning** | **IE-28: resolved, Lean verified.** [Official catalog](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/linear-systems-and-elimination/IE-28/README.md) · [Preprint v2](https://doi.org/10.5281/zenodo.25295487). |
| **Polynomial evaluation and arithmetic complexity** | **MF-25:** the reviewed partial result $d(6)\in\{30,32\}$ is recorded in [OpenProblemsInNLA](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md). [Maintainer's technical review](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/406#issuecomment-7483773443) · [Merged catalog update #430](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/430) · [MF-25 v2 preprint](https://doi.org/10.5281/zenodo.24690891) · [Verification scope](MF25-V2-REVIEW.md). The exact degree-32 density question remains open. |
| **Mathematics of neural networks** | [MAIS-A4 / A5 research index](NeuralNetworkResearch/README.md) · [Papers and reproduction packages](NeuralNetworkResearch/papers/README.md). [O48/O49 preprint](https://doi.org/10.5281/zenodo.25040600), [O52/O57 preprint](https://doi.org/10.5281/zenodo.25040669), [O5 preprint](https://doi.org/10.5281/zenodo.25053990), and the submitted [O45](https://github.com/Math-for-AI-Safety/MAIS/issues/62#issuecomment-7594020159) and [O51](https://github.com/Math-for-AI-Safety/MAIS/issues/65#issuecomment-7594021318) candidate-solution manuscripts. MAIS review is pending. |

The MF-25 catalog entry records the partial result, not a resolution of the remaining density question. Its maintainer replayed the degree-30 chart and checked the pinned Lean build and axiom log for the degree-30 and degree-31 costs and the dichotomy. The separate [Palomar degree-30 comparison](https://github.com/nuodeng33/polynomial-cost-independent-verification/actions/runs/47177329753/job/144506842582) concerns the degree-30 cost theorem only. These reviews do not certify the separate MAIS manuscripts.

[中文成果总览](RESULTS.zh-CN.md) · [Guide to the Lean proofs](MatrixFormal/README.md) · [MF-25 v2 review and verification scope](MF25-V2-REVIEW.md) · [All research targets](FRONTIERS.md)

## Polynomial evaluation

**How many multiplications does a real polynomial require?** Starting from 1 and x, with real linear combinations free, the minimum number of nonscalar multiplications is **six** for every real polynomial of degree exactly 30 and **seven** for every real polynomial of degree exactly 31. [Degree 30 proof](MatrixFormal/MatrixCertificates/Degree30Result.lean) · [Degree 31 proof](MatrixFormal/MatrixCertificates/Degree31Result.lean)

MF-25 asks which degrees admit approximation of every real target by **outputs of the same degree**, using at most six products and Euclidean convergence of coefficients. The largest such degree is 30 or 32. Density at degree 32 remains open. Jarlebring and Lorentzon’s published Conjecture 5.2 instead takes the Zariski closure of **all** six-product outputs before testing degree coverage. The real clause predicts 30, but that closure contains every real polynomial of degree at most 32. [Lean dichotomy](MatrixFormal/MatrixCertificates/MultiplicationDichotomy.lean) · [Ambient closure proof](MatrixFormal/MatrixCertificates/Degree31AmbientClosure.lean) · [Preprint](https://doi.org/10.5281/zenodo.24690891)

| Question | Result and evidence |
| --- | --- |
| When would 32 be the answer? | It suffices to show that three explicit families jointly approximate every real degree-32 target. Each family contains a real open set. [Lean classification](MatrixFormal/MatrixCertificates/MultiplicationClassifyResult.lean) |
| What changes when the closure includes all output degrees? | The full-output real Zariski closure contains every polynomial through degree 32, and its Euclidean closure contains every polynomial through degree 31. These bounds refute the value 30 for the real clause of the published closure conjecture. [Lean proof](MatrixFormal/MatrixCertificates/Degree31AmbientClosure.lean) · [Archived preprint](https://doi.org/10.5281/zenodo.24690891) |
| What is known for an individual degree-32 example? | The degree-32 Taylor polynomial of the exponential has exact real cost six. [Lean theorem](MatrixFormal/MatrixCertificates/Taylor32Cost.lean) · [Independent preprint](https://doi.org/10.5281/zenodo.24690907) · [Reproduction package](MultiplicationBudget/degree32/taylor_exp/Taylor32-reproduction.zip) |

## Neural network mathematics

Recent public work: [O1](https://doi.org/10.5281/zenodo.25085227), [O2](https://doi.org/10.5281/zenodo.25079604), [O3](https://doi.org/10.5281/zenodo.25079690), [O4 v2](https://doi.org/10.5281/zenodo.25114486), [O6 discussion](https://github.com/Math-for-AI-Safety/MAIS/issues/21), and [O8 selection-limit counterexample](https://zenodo.org/records/25235939). See each manuscript and submission for exact theorem and verification scope; MAIS editorial acceptance is not asserted.

The [paper index](NeuralNetworkResearch/papers/README.md) distinguishes public DOI versions from candidate-solution drafts and links the reproduction packages and formalization scope.

| Work | Publication or submission | Verification scope |
| --- | --- | --- |
| Clipped projections in bottleneck ReLU reconstruction (O48/O49) | [Zenodo v1](https://doi.org/10.5281/zenodo.25040600) · [O48](https://github.com/Math-for-AI-Safety/MAIS/issues/58) · [O49](https://github.com/Math-for-AI-Safety/MAIS/issues/60) | Both printed O48 clauses checked in Lean; additional O49 results use classical proofs and component checks. |
| Weight decay and selection of accurate ReLU circuits on finite multiplication tables (O52/O57) | [Zenodo v1](https://doi.org/10.5281/zenodo.25040669) · [O57](https://github.com/Math-for-AI-Safety/MAIS/issues/67) | Static threshold and finite circuit checks in Lean; attraction and spectral selection proved classically. |
| Normalized logits and representation selection on finite multiplication tables (O5) | [Zenodo v1](https://doi.org/10.5281/zenodo.25053990) · [Submission](https://github.com/Math-for-AI-Safety/MAIS/issues/41#issuecomment-7588666011) | Classical limit theorem at generic thresholds and explicit finite-cutoff example; [component-level Lean verification](https://github.com/nuodeng33/open-math-lean-studies/blob/3a4ce09acae2f98884dff7d4fa407751348d39b0/NeuralNetworkResearch/Formal/O5-KERNEL-SCOPE.md). |
| Antipodal dictionary recovery and interference-penalty transfer (O45) | [Pinned PDF](https://github.com/nuodeng33/open-math-lean-studies/blob/19f05330e6cc64c0976f92f09a120d40a0387752/NeuralNetworkResearch/MAIS-O45/MAIS-O45.pdf) · [Submission](https://github.com/Math-for-AI-Safety/MAIS/issues/62#issuecomment-7594020159) | Constructive algebraic recovery test and transfer witness; Lean components and exact arithmetic, with population integration and elimination proved in the manuscript. |
| The regularized phase diagram of the two-feature ReLU model (O51) | [Pinned PDF](https://github.com/nuodeng33/open-math-lean-studies/blob/19f05330e6cc64c0976f92f09a120d40a0387752/NeuralNetworkResearch/MAIS-O51/MAIS-O51.pdf) · [Submission](https://github.com/Math-for-AI-Safety/MAIS/issues/65#issuecomment-7594021318) | Finite algebraic-root candidate diagram, including ties and the threshold; Lean components and exact arithmetic. Global completeness is classical, and the connected-cell enumeration has not been run. |
| Interference–performance frontier (O4) | [Progress on MAIS #63](https://github.com/Math-for-AI-Safety/MAIS/issues/63) · [Research ledger](https://github.com/nuodeng33/open-math-lean-studies/blob/research/mais-neural-network-math/NeuralNetworkResearch/A4-AUDIT.md) | Partial results, including high-sparsity exact frontiers and a fixed-sparsity counterexample to endpoint analyticity; general sparsity and critical cap remain open. |

[O45/O51 reproduction and verification scope](https://github.com/nuodeng33/open-math-lean-studies/blob/19f05330e6cc64c0976f92f09a120d40a0387752/NeuralNetworkResearch/O45-O51-REPRODUCTION.md). MAIS contributions are candidates submitted for review, not claims of editorial acceptance or independent human verification.

## Other results

- **Four-stage collocation.** A positive diagonal exists for every geometric grid with nodes $(q^3,q^2,q,1)$ and $1/3\le q\le 1/2$, making the fourth power of the iteration matrix zero. [Lean theorem](MatrixFormal/MatrixCertificates/Result.lean) · [Paper draft](MatrixResearch/manuscript.pdf)
- **Seven-input ReLU networks.** An exact obstruction applies to a specified comparison-gate architecture. In the larger bias-free integer network class, every finite sample of the seven-input maximum can be matched. Representing twice the maximum everywhere with one unrestricted network remains open. [Proofs and architecture definitions](ReluResearch/README.md)

For build commands and theorem entry points, start with the [Lean guide](MatrixFormal/README.md). The [polynomial results](MultiplicationBudget/README.md), [full-target register](FRONTIERS.md), and [sources and prize rules](RESEARCH.md) give the statements and scope of the other work. This is AI-assisted research. Formal claims refer to the linked Lean theorems.
