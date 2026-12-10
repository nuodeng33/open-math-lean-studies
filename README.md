# Open mathematics with Lean 4

[中文成果总览](RESULTS.zh-CN.md) · [Guide to the Lean proofs](MatrixFormal/README.md) · [MF-25 v2 review and verification scope](MF25-V2-REVIEW.md) · [All research targets](FRONTIERS.md) · [Neural network mathematics (MAIS research in progress)](NeuralNetworkResearch/README.md)

**Neural network preprints.** [Clipped projections, v1](https://doi.org/10.5281/zenodo.25040600) · [Weight decay and accurate group multiplication circuits, v1](https://doi.org/10.5281/zenodo.25040669) · [Citations and all versions](NeuralNetworkResearch/papers/README.md).

**How many multiplications does a real polynomial require?** Starting from 1 and x, with real linear combinations free, the minimum number of nonscalar multiplications is **six** for every real polynomial of degree exactly 30 and **seven** for every real polynomial of degree exactly 31. [Degree 30 proof](MatrixFormal/MatrixCertificates/Degree30Result.lean) · [Degree 31 proof](MatrixFormal/MatrixCertificates/Degree31Result.lean)

MF-25 asks which degrees admit approximation of every real target by **outputs of the same degree**, using at most six products and Euclidean convergence of coefficients. The largest such degree is 30 or 32. Density at degree 32 remains open. Jarlebring and Lorentzon’s published Conjecture 5.2 instead takes the Zariski closure of **all** six-product outputs before testing degree coverage. The real clause predicts 30, but that closure contains every real polynomial of degree at most 32. [Lean dichotomy](MatrixFormal/MatrixCertificates/MultiplicationDichotomy.lean) · [Ambient closure proof](MatrixFormal/MatrixCertificates/Degree31AmbientClosure.lean) · [Preprint](https://doi.org/10.5281/zenodo.24690891)

| Question | Result and evidence |
| --- | --- |
| When would 32 be the answer? | It suffices to show that three explicit families jointly approximate every real degree-32 target. Each family contains a real open set. [Lean classification](MatrixFormal/MatrixCertificates/MultiplicationClassifyResult.lean) |
| What changes when the closure includes all output degrees? | The full-output real Zariski closure contains every polynomial through degree 32, and its Euclidean closure contains every polynomial through degree 31. These bounds refute the value 30 for the real clause of the published closure conjecture. [Lean proof](MatrixFormal/MatrixCertificates/Degree31AmbientClosure.lean) · [Archived preprint](https://doi.org/10.5281/zenodo.24690891) |
| What is known for an individual degree-32 example? | The degree-32 Taylor polynomial of the exponential has exact real cost six. [Lean theorem](MatrixFormal/MatrixCertificates/Taylor32Cost.lean) · [Independent preprint](https://doi.org/10.5281/zenodo.24690907) · [Reproduction package](MultiplicationBudget/degree32/taylor_exp/Taylor32-reproduction.zip) |

## Neural network mathematics — research in progress

The independent [MAIS research module](NeuralNetworkResearch/README.md) investigates constrained network optimization, representation geometry and training dynamics. Its initial candidate proofs concern O48, O49, O51, O52, O55 and O92. Exact symbolic checks are included; these are research drafts, not yet end-to-end Lean theorems or accepted MAIS resolutions. Existing results and their verification scope are unchanged.

## Other results

- **Four-stage collocation.** A positive diagonal exists for every geometric grid with nodes $(q^3,q^2,q,1)$ and $1/3\le q\le 1/2$, making the fourth power of the iteration matrix zero. [Lean theorem](MatrixFormal/MatrixCertificates/Result.lean) · [Paper draft](MatrixResearch/manuscript.pdf)
- **Seven-input ReLU networks.** An exact obstruction applies to a specified comparison-gate architecture. In the larger bias-free integer network class, every finite sample of the seven-input maximum can be matched. Representing twice the maximum everywhere with one unrestricted network remains open. [Proofs and architecture definitions](ReluResearch/README.md)

For build commands and theorem entry points, start with the [Lean guide](MatrixFormal/README.md). The [polynomial results](MultiplicationBudget/README.md), [full-target register](FRONTIERS.md), and [sources and prize rules](RESEARCH.md) give the statements and scope of the other work. This is AI-assisted research. Formal claims refer to the linked Lean theorems..
