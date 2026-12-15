# Open mathematics with Lean 4

Minrui Xu · [ORCID 0009-0004-9123-7093](https://orcid.org/0009-0004-9123-7093)

AI-assisted mathematical research, with versioned manuscripts, Lean certificates, exact-arithmetic replays, and explicit verification scope.

## Research at a glance

| Research track | Current results and evidence |
| --- | --- |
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
- **FR-03, Paley-frame column subsets.** The problem remains open. [Research package](FR03PaleyResearch/README.md) · [Catalog entry](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/frames-and-matrix-designs/FR-03). The package contains the standard Gram/Seidel reduction, written out precisely and checked in Lean, including its equivalence with a uniform real quadratic-form bound; a calibration of what a positive answer would imply; a modest unconditional extension of known progression supports by an arbitrary set of size at most \(c\sqrt{p}/(1+\log p)\), with the exponent unchanged, Lean-checked with the Heath-Brown–Pierce and Weil inputs as explicit hypotheses; a conditional theorem under a bilinear Paley-sum hypothesis; an explanation of the barrier for Weil-moment methods; and numerics that are heuristic lower bounds only. The reduction is the standard one.

For build commands and theorem entry points, start with the [Lean guide](MatrixFormal/README.md). The [polynomial results](MultiplicationBudget/README.md), [full-target register](FRONTIERS.md), and [sources and prize rules](RESEARCH.md) give the statements and scope of the other work. This is AI-assisted research. Formal claims refer to the linked Lean theorems.
