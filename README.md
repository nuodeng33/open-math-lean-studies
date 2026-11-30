# Open mathematics with Lean 4

[中文成果总览](RESULTS.zh-CN.md) · [Guide to the Lean proofs](MatrixFormal/README.md) · [All research targets](FRONTIERS.md)

**How many matrix products suffice for a real polynomial?** In the MF-25 same-degree Euclidean model, every polynomial of degree 30 has exact cost six, and every polynomial of degree 31 has exact cost seven. The maximum degree attainable densely with six products is **30 or 32**. Degree 32 remains open. [Lean dichotomy](MatrixFormal/MatrixCertificates/MultiplicationDichotomy.lean) · [Paper draft](MultiplicationBudget/degree30/manuscript.pdf)

| Question | Result and evidence |
| --- | --- |
| When would 32 be the answer? | It suffices to show that three explicit families jointly approximate every real degree-32 target. Each family contains a real open set. [Lean classification](MatrixFormal/MatrixCertificates/MultiplicationClassifyResult.lean) |
| How far has the parity computation reached? | For one target valuation of family B, 129 of 132 stable contributions have individual parities, and groups 4 and 5 have even sum. The known subtotal is odd. Group 1 and the nonstable contribution remain open. [Computational record](MultiplicationBudget/degree32/parity/README.md) |
| What changes when the closure includes all output degrees? | The full-output real Zariski closure contains every polynomial through degree 32, and its Euclidean closure contains every polynomial through degree 31. These bounds refute the value 30 for the real clause of the published closure conjecture. [Lean proof](MatrixFormal/MatrixCertificates/Degree31AmbientClosure.lean) · [Archived preprint](https://doi.org/10.5281/zenodo.24666200) |
| What do the real A-chart calculations show? | On one rational system a certificate represents 132 complex points, six with positive real half-difference square. Separate calculations treat a finite-field line and a specified chart at infinity. [A-family certificates and their scope](MultiplicationBudget/degree32/a_exchange/README.md) |
| What is known for an individual degree-32 example? | The degree-32 Taylor polynomial of the exponential has exact real cost six. [Lean theorem](MatrixFormal/MatrixCertificates/Taylor32Cost.lean) · [Release with paper and replay](https://github.com/nuodeng33/open-math-lean-studies/releases/tag/taylor32-real-six-v1) |

## Other results

- **Four-stage collocation.** A positive diagonal exists for every geometric grid with nodes $(q^3,q^2,q,1)$ and $1/3\le q\le 1/2$, making the fourth power of the iteration matrix zero. [Lean theorem](MatrixFormal/MatrixCertificates/Result.lean) · [Paper draft](MatrixResearch/manuscript.pdf)
- **Seven-input ReLU networks.** An exact obstruction applies to a specified comparison-gate architecture. In the larger bias-free integer network class, every finite sample of the seven-input maximum can be matched. Representing twice the maximum everywhere with one unrestricted network remains open. [Proofs and architecture definitions](ReluResearch/README.md)

For build commands and theorem entry points, start with the [Lean guide](MatrixFormal/README.md). The [polynomial results](MultiplicationBudget/README.md), [full-target register](FRONTIERS.md), and [sources and prize rules](RESEARCH.md) give the statements and scope of the other work. This is AI-assisted research. Formal claims refer to the linked Lean theorems; the parity checkpoint has separate computer-algebra evidence.
