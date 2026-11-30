# Four-stage collocation and seven-input ReLU networks

Lean 4 research on real polynomial evaluation, four-stage collocation and seven-input ReLU networks, with human-readable arguments and reproducible checks. The full questions and the bounds of each theorem are recorded in the research register. Historical priority has not been independently established.

[中文成果总览](RESULTS.zh-CN.md) · [Degree-32 real-geometry certificates](MultiplicationBudget/degree32/a_exchange/)

## Full six-product closure over the reals

The real clause of Jarlebring and Lorentzon's Conjecture 5.2 predicts 30
for the maximum taken after closing the full six-product output set. Lean
proves a lower bound of 32 for the paper's real Zariski closure and 31
for full-output Euclidean closure. Both bounds exclude 30. The separate
MF-25 same-degree question below remains open.
[Published conjecture](https://epubs.siam.org/doi/10.1137/25M1779036) · [Lean refutation](MatrixFormal/MatrixCertificates/Degree31AmbientClosure.lean)

## Real evaluation of the degree-32 Taylor polynomial

The degree-32 Taylor polynomial of the exponential has exact real multiplication cost six. A verified real circuit attains the bound, and the degree-15 square-error obstruction rules out all five-gate programs. [Proof and replay](MultiplicationBudget/degree32/taylor_exp/README.md)

## Exact multiplication cost at degree 30

Every real polynomial of degree exactly 30 has minimum straight-line cost **six nonscalar multiplications** when real linear combinations of available registers are free. Every polynomial of degree exactly 31 has minimum cost **seven**. Lean checks the coefficient certificate, scaling argument, gate-count lower bounds, and the exclusion of dense coverage at every degree above 32. The remaining question is global six-product same-degree density at degree 32.

[Paper draft (PDF)](MultiplicationBudget/degree30/manuscript.pdf) · [Exact degree-30 cost](MatrixFormal/MatrixCertificates/Degree30Result.lean) · [Exact degree-31 cost](MatrixFormal/MatrixCertificates/Degree31Result.lean) · [The full maximum is 30 or 32](MatrixFormal/MatrixCertificates/MultiplicationDichotomy.lean) · [Certificate and replay](MultiplicationBudget/degree30)

For degree 32, Lean certifies that global density is equivalent to density of the union of three register schedules. Their final two products have degrees 16 then 32, 20 then 32, or 24 then 32. Each image contains a real open set. The theorem leaves open whether the union misses an open region. [Classification and verification](MatrixFormal/MatrixCertificates/MultiplicationClassifyResult.lean)

In the centered effective model for the 20 then 32 schedule, two explicit integer parameter vectors give the same polynomial. Lean proves that every sufficiently close centered monic target has two actual six-product circuits with different degree-eight coefficients in the degree-twelve register. A separate exact interval calculation gives at least 314 distinct degree-six coefficients of the degree-eight register throughout a neighborhood of the first benchmark target. This bounds the generic degree of the centered effective map from below. Its parity remains open. [Two-branch Lean proof](MatrixFormal/MatrixCertificates/Degree32TwoBranches.lean) · [314-branch certificates and verifier](https://github.com/nuodeng33/open-math-lean-studies/releases/download/mf25-degree32-sample-2048/b-314-branches.zip)

Over characteristic zero, three successive coordinate exchanges for the centered effective B map have generic degrees 36, 354, and 2,658. The computations keep the remaining source and target coordinates as independent parameters. Two more exchanges are needed for the full degree. Lean checks the general field-norm identity that preserves multiplicity in an exchange. The accompanying archive gives the pole arguments and exact arithmetic checks for the three degrees. For the ordered normalized A and C maps, Lean proves even cardinality of every finite complex fibre over real targets outside a proper algebraic exception. [Field-exchange theorem](MatrixFormal/MatrixCertificates/MultiplicationFieldExchange.lean) · [Three degree certificates](https://github.com/nuodeng33/open-math-lean-studies/releases/download/mf25-degree32-sample-2048/B-field-exchange-2658.zip) · [A and C parity](MatrixFormal/MatrixCertificates/MultiplicationSwapParity.lean)

For the normalized A and C charts, a real unordered pair of operand rows lifts to two real rows exactly when its symmetric rank-at-most-one matrix of half-difference products has nonnegative trace. Positive trace gives two orderings, and negative trace gives conjugate rows. For C an explicit rational degree-32 target has both types of representation throughout a neighborhood in the 33 real coefficients. The A certificate obtains coexistence near a separate target by a submersion argument. Deciding whether the three real charts jointly miss an open set still requires a global argument. [Lean real-lift criterion](MatrixFormal/MatrixCertificates/MultiplicationRealFactorDescent.lean) · [C neighborhood theorem](MatrixFormal/MatrixCertificates/Product24TwinNeighborhood.lean) · [Exact A and C certificates](https://github.com/nuodeng33/open-math-lean-studies/releases/download/mf25-degree32-sample-2048/AC-real-forms.zip)

## A positive diagonal on a full interval of collocation grids

For every real $q$ between $1/3$ and $1/2$, inclusive, consider the nodes $(q^3,q^2,q,1)$. Let $A$ be their four-stage integration matrix. Entry $(i,j)$ is the integral of the $j$-th Lagrange basis polynomial from zero to node $i$. There exists a positive real diagonal matrix $D$, depending on $q$, such that

$$ (I-D^{-1}A)^4=0. $$

The Lean theorem uses the ascending nodes and actual real integrals. The proof covers the continuum with two rational contraction certificates, split at $q=5/12$. The existence statement allows different local solutions at the shared endpoint. The general research question allows any four distinct positive nodes.

[Paper draft (PDF)](MatrixResearch/manuscript.pdf) · [LaTeX source](MatrixResearch/manuscript.tex) · [Formal theorem](MatrixFormal/MatrixCertificates/Result.lean) · [Exact certificate](MatrixResearch/certificate.json)

## A separation result for MAX7 and a limit of sample-based testing

For a class of two-hidden-layer integer ReLU networks built from anchored comparison gates, a signed functional on 79 integer input points rules out every nonzero integer multiple of the seven-input maximum. The number of gates and their output coefficients can vary. The definition of the gate class is given in the research note.

For the larger class of bias-free integer-weight networks with two hidden layers, any finite set of real seven-vectors admits one network that matches the maximum at every chosen point. The construction is positively homogeneous, so it also matches on the nonnegative rays through those points. The network may depend on the sample. The original question asks whether one fixed network computes twice the maximum everywhere on real seven-dimensional space.

[Proof and architecture definitions](ReluResearch/README.md) · [Restricted obstruction](ReluResearch/ReluResearch/Max7Real.lean) · [Arbitrary finite real samples](ReluResearch/ReluResearch/Max7RealSamples.lean)

## Reproduce the checks

Use Lean and Lake via elan with the committed Lean 4.24.0 toolchain and Mathlib manifests. Python 3 with its standard library suffices for both certificate replays and the ReLU witness. The optional matrix certificate discovery script uses NumPy.

```sh
python3 MatrixResearch/verify.py
python3 MatrixResearch/replay.py
python3 ReluResearch/anchor_search.py
python3 MultiplicationBudget/degree30/verify.py

cd MatrixFormal
lake exe cache get Mathlib.Tactic Mathlib.Topology.MetricSpace.Contracting Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff Mathlib.LinearAlgebra.Lagrange Mathlib.Analysis.SpecialFunctions.Integrals.Basic
lake build MatrixCertificates.Result
lake build MatrixCertificates.Degree30Result

cd ../ReluResearch
lake exe cache get Mathlib.Data.Real.Basic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Tactic.Ring Mathlib.Data.Real.Archimedean Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Tactic.Linarith
lake build
```

On machines with limited RAM, build the eight row modules sequentially before building the matrix theorem, as in the [continuous integration job](.github/workflows/verify.yml). The headline proofs report their transitive axioms; the reports contain only standard Lean/Mathlib axioms. The matrix manuscript is a research draft. AI assistance was used for the derivations, formal proofs, code, and exposition.

[Research on all eight targets and verification boundaries](FRONTIERS.md) · [Original candidate register, sources and prize status](RESEARCH.md)
