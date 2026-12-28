# The two-term deficit for real polynomial evaluation with unrestricted intermediate degrees

[Minrui Xu](https://orcid.org/0009-0004-9123-7093) and [Zemao Wang](https://orcid.org/0009-0005-3548-9891) · [Structural Competition in Computation, second edition](https://doi.org/10.5281/zenodo.25709230) · Chapter 5, *Asymptotic deficit and the dimension of a prefix family*

For real polynomial evaluation with m nonscalar products, let d(m) be the largest degree at which every target can be approximated by outputs of exactly that degree. The deficit m² − d(m) is eventually positive, with reciprocal form m²/(m² − d(m)) = log₂ m + log₂ log₂ m + O(1). The comparison includes equivalent additive expansions, an exact evaluation range, a uniform obstruction above the upper threshold and a leading limit valid up to the algebraic boundary. For m at least ten, every degree at least m(m − 1) admits a nonzero rational polynomial relation on the entire same-degree closure.

## Mathematical setting

Begin with $1,X$. Each gate adjoins the product of two members of the available real span. All linear operations are free. The intermediates may exceed the final degree and cancel. Write $E_{m,r}$ for the $(r+1)$-tuples of coefficients of actual outputs with at most $m$ products and nonzero coefficient in degree $r$, with every higher coefficient zero. Even for $r=0$ the leading coefficient must be nonzero.

The Euclidean density test requires the closure of $E_{m,r}$ to contain every degree-$r$ target. The algebraic test asks whether every rational polynomial vanishing on $E_{m,r}$ is identically zero. The respective maximal degrees are $d(m)$ and $D(m)$. Put
$$
T=\log_2m,\quad V=\log_2T,\quad S=m^2/T^2,\quad L=m^2/(T+V),\quad \Delta=m^2-d(m).
$$
The deficit uses real subtraction. All asymptotics refer to natural $m\to\infty$.

## What is compared

[Comparator](comparator.book05.json) selects 11 theorems. The [Challenge](statement/Book05Challenge.lean) states the targets. The [Solution](proof/Book05Solution.lean) supplies the proofs. The selection concerns the real boundary and related algebraic obstructions in Sections 5.1–5.10. The asymptotic theorems concern sufficiently large budgets, while the last three statements have the explicit threshold ten. Links on declaration names point to the edition’s indexed sources or, for additional statements, to their local proofs. The [source map](SOURCE-MAP.tsv) identifies the original proof modules.

- [`MultiplicationBudget.RollingFourier.chapter5_formula_one_all_forms`](https://github.com/nuodeng33/open-math-lean-studies/blob/842df5cff43432a86a1e0f46f400ace4af3f8989/MonographV2/Chapter05/Rolling/src/SecondTermExactConsumer.lean#L8) · For the unrestricted real same-degree problem the deficit is eventually positive. It satisfies both $\Delta=L+O(S)$ and $\Delta=m^2/T-m^2V/T^2+O(S)$, and the reciprocal remainder $m^2/\Delta-(T+V)$ is bounded.
- [`MultiplicationBudget.RollingFourier.chapter5_reverse_bound`](proof/RollingFourier/SecondOrderConverse.lean#L267) · For some $C>0$ and all sufficiently large $m$, density fails at every integer $r>m^2-L+CS$. The quantifier over $r$ is uniform at each such $m$.
- [`MultiplicationBudget.TaperedConstruction.real_evaluation`](proof/TaperedConstruction/Forward.lean#L23) · For all sufficiently large $m$, every real polynomial with natural degree at most $m^2-L-48S$ has an exact program of cost at most $m$.
- [`MultiplicationBudget.TaperedConstruction.exact_through`](https://github.com/nuodeng33/open-math-lean-studies/blob/fe18309ba63388af480aa1ebd3190139ce9bdd05/Monograph/TaperedConstruction/Main.lean#L15) · The all-target lower construction holds with a single constant in the error allowance $CS$. This is the existence form of the preceding numerical bound.
- [`MultiplicationBudget.TaperedConstruction.two_term_iff_reverse`](https://github.com/nuodeng33/open-math-lean-studies/blob/fe18309ba63388af480aa1ebd3190139ce9bdd05/Monograph/TaperedConstruction/Main.lean#L22) · For this model the two-term additive estimate and the stated reverse bound are equivalent. The preceding exact construction underlies the converse direction of the equivalence.
- [`MultiplicationBudget.SharpLimits.sharp_obstruction`](https://github.com/nuodeng33/open-math-lean-studies/blob/fe18309ba63388af480aa1ebd3190139ce9bdd05/Monograph/SharpLimits/Obstruction.lean#L14) · For every real $c<1$ and all sufficiently large $m$, each degree $r\ge m^2-cm^2/T$ admits a nontrivial rational coefficient identity on the corresponding outputs.
- [`MultiplicationBudget.SharpLimits.limit`](https://github.com/nuodeng33/open-math-lean-studies/blob/fe18309ba63388af480aa1ebd3190139ce9bdd05/Monograph/SharpLimits/Main.lean#L18) · For every natural-valued sequence $a$ with $d(m)\le a(m)\le D(m)$ for all $m$, the normalized quantity $(m^2-a(m))T/m^2$ tends to one.
- [`MultiplicationBudget.SharpLimits.gap_small`](https://github.com/nuodeng33/open-math-lean-studies/blob/fe18309ba63388af480aa1ebd3190139ce9bdd05/Monograph/SharpLimits/Main.lean#L55) · The difference $D(m)-d(m)$ is $o(m^2/T)$. This is a leading-scale comparison.
- [`MultiplicationBudget.KhanSieve.closed_identity`](https://github.com/nuodeng33/open-math-lean-studies/blob/fe18309ba63388af480aa1ebd3190139ce9bdd05/Monograph/KhanSieve/Closure.lean#L14) · For each $m\ge10$ and $r\ge m(m-1)$ there is a nonzero rational polynomial in $r+1$ coefficient variables vanishing on the entire Euclidean closure of the exact-degree outputs.
- [`MultiplicationBudget.KhanSieve.nowhere_dense`](https://github.com/nuodeng33/open-math-lean-studies/blob/fe18309ba63388af480aa1ebd3190139ce9bdd05/Monograph/KhanSieve/Closure.lean#L30) · In the same range the closure of the exact-degree outputs has empty interior in coefficient space.
- [`MultiplicationBudget.KhanSieve.independent_separation`](https://github.com/nuodeng33/open-math-lean-studies/blob/fe18309ba63388af480aa1ebd3190139ce9bdd05/Monograph/KhanSieve/Closure.lean#L42) · For the same $m,r$, a coefficient vector algebraically independent over the rationals has nonzero leading coefficient and lies a strictly positive distance from every such output. The separation radius can depend on the vector.

## Scope and relation to earlier work

Only the leading term is asserted for arbitrary intermediate sequences between the real and algebraic boundaries. The two-term law is for the real boundary. No value of its bounded remainder or exact fixed-budget formula is determined. The prefix-dimension questions in §5.11 and separate sequential preparation variants are outside this comparison.

Chapter 1 uses the same cost and density definitions at six products. The tapered construction develops the approach of Danilo Hernandez. The high-degree obstruction adapts Ashhad Khan’s field-of-definition approach and extends the explicit budget range from nineteen down to ten.

- [On the number of nonscalar multiplications necessary to evaluate polynomials](https://doi.org/10.1137/0202007) · The nonscalar cost model allows real scalar linear combinations at no cost.
- [Open Problems in Numerical Linear Algebra, MF-25](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/d93f90a789551c66ebfce8d54400ab2f7377f55d/matrix-functions-and-stability/MF-25/README.md) · Source of the same-degree, real coefficient approximation question.
- [Structural Competition in Computation: Multiplicative Complexity, Real Algebraic Geometry, and Adaptive Approximation](https://doi.org/10.5281/zenodo.25578336) · First edition. The stable reference for the selection here is the second edition and its verification index.
- [MF-25, Conjecture 2: every budget, asymptotically sharp](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/55a7c3674b36bc4085e370c901544e36548c566d/references/hernandez-mf25-2026-12-01/SOLUTION.md) · The cited construction gives the first-order ratio d(m)/m² tending to one. Section 5.3 develops a tapered construction for a finer loss estimate.
- [A degree obstruction for polynomial evaluation with a fixed product budget](https://github.com/akhan343/Mathematics/blob/1be5447aa3b07a81f5e4d00fcbb6f60aa54524fd/polynomial-evaluation/mf25.pdf) · Theorem 1.1 treats budgets from nineteen. The chapter builds on the independent-output and normalized-gate methods.
- [Two terms of the deficit for the unrestricted MF-25 problem](https://github.com/nuodeng33/open-math-lean-studies/blob/9cb4492429ef0e7cd4545874d4c7b2ac36c991f2/MultiplicationBudget/general-degree/SECOND-TERM.md) · Research note linked in the book, reference [6], including both equivalent expansions.

## Authorship, sources and checks

Minrui Xu developed the mathematical framework and the design of the Lean formalization, performed formal analysis and wrote and revised the text. Zemao Wang contributed computing resources and supported reproducibility checks. Minrui Xu maintains this submission. The authors credit OpenAI ChatGPT and Codex with assistance in mathematical exploration, proofs and review, programming and preparation of the manuscript. The authors also credit Google Gemini with formalization work on Chapters 2 to 5 and with suggesting the book's subtitle. Codex assisted with this adaptation.

The [source records](https://github.com/nuodeng33/open-math-lean-studies/tree/842df5cff43432a86a1e0f46f400ace4af3f8989/MonographV2) use Lean 4.37.1 and Mathlib revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The [combined check](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52239103168) inspected evidence for the book. Counts in separate proof groups may include shared imports. The present comparison allows only `propext`, `Classical.choice` and `Quot.sound`. Intentional statement placeholders belong to the Challenge. No external human peer review or priority claim is implied.

The submitted material is released under [CC BY 4.0](LICENSE). The selection and its packaging adapt the cited proof sources. External dependencies retain their own licenses. See [formalization.yaml](formalization.yaml) for provenance and classification.

## Release and reproducibility

This independent comparison is for chapter 5 of [the second edition](https://doi.org/10.5281/zenodo.25709230) by Minrui Xu and Zemao Wang. The [book archive](https://github.com/nuodeng33/open-math-lean-studies/tree/7716a20f12b767da2a2ff13359d6fc23b38d50bb/MonographV2/Publication) includes the chapter text and its declaration index. [SOURCE-MAP.tsv](SOURCE-MAP.tsv) identifies 694 imported source files and their checksums. The original second-edition proof snapshot is [pinned here](https://github.com/nuodeng33/open-math-lean-studies/tree/842df5cff43432a86a1e0f46f400ace4af3f8989). The mapped imports preserve the original file contents. The comparison statements, solution entry point, configuration, metadata and workflow are specific to this release.

Use Lean 4.37.1 with this manifest. Run `lake exe cache get` and then `lake build Book05Solution Book05Challenge`. The independent Challenge deliberately has statement placeholders. Its purpose is to specify the claims, while the proof graph is imported by the Solution. The [verification workflow](.github/workflows/palomar-preflight.yml) uses the full Palomar checks with [the chapter configuration](comparator.book05.json). This edition retains the source attribution and [CC BY 4.0](LICENSE) terms. Independently fetched dependencies retain their own licenses.
