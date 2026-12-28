# Fixed programs and robust components for sign approximation over a family of gaps

[Minrui Xu](https://orcid.org/0009-0004-9123-7093) and [Zemao Wang](https://orcid.org/0009-0005-3548-9891) · [Structural Competition in Computation, second edition](https://doi.org/10.5281/zenodo.25709230) · Chapter 10, *Shared computation, sign approximation and joint error*

In the real polynomial sign-approximation problem MF-01, for any product budget and any nonempty family of gaps in (0,1), the infimum of the worst absolute error of a single fixed program equals the supremum of the gapwise infima. At zero products a different objective, the least uniform excess over each gap’s own optimum, has exact value 1/8. At four products one robust component of the specified universal presentation can approximate the full error profile of any feasible reference program, uniformly in the gap. This property persists under continuous open surjections onto that presentation with connected fibers.

## Mathematical setting

Start with real affine polynomials, allow free linear combinations and charge one gate for each product. A budget of $m$ products can include zero or redundant gates. The compiler has $(2m+1)(m+2)$ real weight slots. Fix a nonempty gap set $D\subset(0,1)$ and a nonempty set $A$ of allowed weight vectors. There is no compactness or closedness condition on $A$. For a polynomial $p$ write
$$
e_\delta(p)=\max_{\delta\le x\le1}\max\{|p(x)-1|, |p(-x)+1|\}.
$$
Write $v_A(\delta)$ for the infimum over weights in $A$ and $E_m(\delta)$ for the infimum over all feasible outputs. At $\delta=0$ the two tests still impose both signs at zero. Positive-gap statements agree with the original two-interval sign objective.

For four products let $f$ record the two output traces on the full interval $[0,1]$. The robust locus is the interior of the set of open points relative to the closed range. The stable core $M$ is the union of all restrictions on which the map is open into the closed range. The universal presentation over the full weight space $P$ is $(P\times\{0\})\cup(M\times(0,1])$ with projection to $P$. A set of projected weights tracks a profile if for each feasible reference polynomial and each positive tolerance it contains one vector whose program has absolute error within that tolerance of the reference error **at every gap**.

## What is compared

[Comparator](comparator.book10.json) selects 12 theorems. The [Challenge](statement/Book10Challenge.lean) states the targets. The [Solution](proof/Book10Solution.lean) supplies the proofs. The comparison selects the MF-01 minimax and component results from Sections 10.2 and 10.2.1, including a polynomial stretch estimate and the compiler correspondence. Links on declaration names point to the edition’s indexed sources or, for additional statements, to their local proofs. The [source map](SOURCE-MAP.tsv) identifies the original proof modules.

- [`SignBudget.Stretch.expand_fits`](https://github.com/nuodeng33/open-math-lean-studies/blob/672fbd9bd4749a4c46a0e2e7419a63cb2ad3377a/SignBudget/Lean/SignBudget/Stretch.lean#L98) · If $0<a\le b$, $\deg P\le2^m$, $\varepsilon>0$ and the two tests at $1-a$ hold with bound $\varepsilon$, the tests at $1-b$ hold with bound $(b/a)^{2(2^m)^2}\varepsilon$.
- [`SignCompetition.program_feasible`](proof/SignCompetition/Circuit.lean#L25) · For any real vector in the fixed compiler layout, its readout is feasible with $m$ products.
- [`SignCompetition.compile`](proof/SignCompetition/Circuit.lean#L36) · Every feasible polynomial has a representative in that layout, including computations with unused slots.
- [`SignCompetition.freeze`](proof/SignCompetition/Gaps.lean#L42) · If for each gap in $D$ some weight vector in $A$ meets error bound $\varepsilon$, then for every $\eta>\varepsilon$ one vector in $A$ meets the bound $\eta$ at $\inf D$. The selected vector may depend on the tolerance.
- [`SignCompetition.worst_gap`](proof/SignCompetition/Gaps.lean#L103) · For a nonempty allowed weight set $A$, the supremum of the gapwise infima over $D$ equals the infimum at $\inf D$, even if $D$ omits its lower endpoint.
- [`SignCompetition.minimax`](https://github.com/nuodeng33/open-math-lean-studies/blob/eccec03246546d55c8436fe3e242baeed9691443/SignCompetition/Lean/SignCompetition/Gaps.lean#L121) · For every nonempty $A$ the infimum of uniform absolute error bounds obtained by one fixed vector on $D$ equals $\sup_{\delta\in D}v_A(\delta)$. The infimum need not be attained.
- [`SignCompetition.original_minimax`](https://github.com/nuodeng33/open-math-lean-studies/blob/eccec03246546d55c8436fe3e242baeed9691443/SignCompetition/Lean/SignCompetition/Gaps.lean#L130) · For all weights and any budget, the same fixed-program infimum equals the supremum of the original MF-01 optimal errors over $D$ and equals $E_m(\inf D)$.
- [`SignCompetition.full_interval`](proof/SignCompetition/Gaps.lean#L140) · For every finite budget the supremum of the pointwise optimal errors over all $0<\delta<1$ is one, and one program simultaneously meets bound one at all those gaps.
- [`SignCompetition.Zero.error`](proof/SignCompetition/Zero.lean#L33) · At zero products and $0<\delta<1$, the exact optimum is $E_0(\delta)=(1-\delta)/(1+\delta)$.
- [`SignCompetition.Zero.fixed_excess`](https://github.com/nuodeng33/open-math-lean-studies/blob/eccec03246546d55c8436fe3e242baeed9691443/SignCompetition/Lean/SignCompetition/Zero.lean#L96) · For an affine program fixed before seeing the gap, the least uniform additive excess over $E_0(\delta)$ on $0<\delta<1$ is $1/8$. The proof uses the line $9X/8$ for the upper bound.
- [`SignCompetition.Four.robust_tracks`](proof/SignCompetition/Bridge.lean#L71) · For the universal presentation of the four-product trace map, one robust component tracks the full error profile of every feasible reference polynomial. A single vector works on all gaps for each prescribed reference and tolerance.
- [`SignCompetition.Four.robust_all_gaps`](https://github.com/nuodeng33/open-math-lean-studies/blob/eccec03246546d55c8436fe3e242baeed9691443/SignCompetition/Lean/SignCompetition/Bridge.lean#L108) · For any continuous open surjection onto that universal presentation with connected fibers, one robust component of the composite still tracks every reference profile. Its projected weights have the unrestricted pointwise infimum at every positive admissible gap and can meet each strictly looser error tolerance. Weights for this last statement may vary with the gap.

## Scope and relation to earlier work

The uniform minimax equality permits approximation to the infimum. It gives no single optimizer for all pointwise optima. The robust statement fixes a component and permits weights to vary. It applies to the specified four-product presentation and the indicated maps onto it. The other applications in Chapter 10, including the seven marked positions, the 45-coordinate local counts and the separate moving-gap asymptotics, are outside this comparison.

The zero-budget error is also used for the artificial split of Chapter 7. Here it enters a sharp uniform excess bound. Minrui Xu’s separate sign paper supplies the related fixed-budget error setting. Its endpoint constants and moving-gap results are not submitted as these theorems.

- [Open Problems in Numerical Linear Algebra, MF-01. Optimal sign approximation with a multiplication budget](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/11de7506a4a093b278f46be418acaf1c35c66e32/matrix-functions-and-stability/MF-01/README.md) · Source of the approximation problem on two real intervals with a free-linear product budget.
- [On the number of nonscalar multiplications necessary to evaluate polynomials](https://doi.org/10.1137/0202007) · The nonscalar cost model allows real scalar linear combinations at no cost.
- [Structural Competition in Computation: Multiplicative Complexity, Real Algebraic Geometry, and Adaptive Approximation](https://doi.org/10.5281/zenodo.25578336) · First edition. The stable reference for the selection here is the second edition and its verification index.
- [Endpoint Constants and Moving Gaps in Sign Approximation with a Multiplication Budget](https://doi.org/10.5281/zenodo.25578438) · The companion account cited as [31] in the second edition treats the sign error and fixed-budget estimates.

## Authorship, sources and checks

Minrui Xu developed the mathematical framework and the design of the Lean formalization, performed formal analysis and wrote and revised the text. Zemao Wang contributed computing resources and supported reproducibility checks. Minrui Xu maintains this submission. The authors credit OpenAI ChatGPT and Codex with assistance in mathematical exploration, proofs and review, programming and preparation of the manuscript. The authors also credit Google Gemini with formalization work on Chapters 2 to 5 and with suggesting the book's subtitle. Codex assisted with this adaptation.

The [source records](https://github.com/nuodeng33/open-math-lean-studies/tree/842df5cff43432a86a1e0f46f400ace4af3f8989/MonographV2) use Lean 4.37.1 and Mathlib revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The [combined check](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52239103168) inspected evidence for the book. Counts in separate proof groups may include shared imports. The present comparison allows only `propext`, `Classical.choice` and `Quot.sound`. Intentional statement placeholders belong to the Challenge. No external human peer review or priority claim is implied.

The submitted material is released under [CC BY 4.0](LICENSE). The selection and its packaging adapt the cited proof sources. External dependencies retain their own licenses. See [formalization.yaml](formalization.yaml) for provenance and classification.

## Release and reproducibility

This independent comparison is for chapter 10 of [the second edition](https://doi.org/10.5281/zenodo.25709230) by Minrui Xu and Zemao Wang. The [book archive](https://github.com/nuodeng33/open-math-lean-studies/tree/7716a20f12b767da2a2ff13359d6fc23b38d50bb/MonographV2/Publication) includes the chapter text and its declaration index. [SOURCE-MAP.tsv](SOURCE-MAP.tsv) identifies 73 imported source files and their checksums. The original second-edition proof snapshot is [pinned here](https://github.com/nuodeng33/open-math-lean-studies/tree/842df5cff43432a86a1e0f46f400ace4af3f8989). The mapped imports preserve the original file contents. The comparison statements, solution entry point, configuration, metadata and workflow are specific to this release.

Use Lean 4.37.1 with this manifest. Run `lake exe cache get` and then `lake build Book10Solution Book10Challenge`. The independent Challenge deliberately has statement placeholders. Its purpose is to specify the claims, while the proof graph is imported by the Solution. The [verification workflow](.github/workflows/palomar-preflight.yml) uses the full Palomar checks with [the chapter configuration](comparator.book10.json). This edition retains the source attribution and [CC BY 4.0](LICENSE) terms. Independently fetched dependencies retain their own licenses.
