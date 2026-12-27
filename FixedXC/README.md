# Power savings for nonnegative rank and extension complexity in fixed dimension

[Minrui Xu](https://orcid.org/0009-0004-9123-7093) · Lean 4.37.1

[Paper](Paper/fixed-dimension.pdf) · [LaTeX source](Paper/fixed-dimension.tex) · [Manuscript review](Verification/paper-review.md)

[Preprint v1 · DOI 10.5281/zenodo.25680563](https://doi.org/10.5281/zenodo.25680563) · [Lean and source ZIP](https://zenodo.org/records/25680563/files/FixedXC-source-v1.zip?download=1) · [Public record](Publication/README.md) · [Follow-up on the planar issue](https://github.com/google-deepmind/formal-conjectures/issues/12315#issuecomment-8116238964)

For each fixed ordinary rank bound $r$, there is a number $0<\eta_r\le 1/2$ such that **every** nonnegative real matrix with $n\ge 1$ rows and rank at most $r$ has a nonnegative factorization of width at most $2n^{1-\eta_r}$. The columns may be indexed by an arbitrary set. There is one dictionary shared by all columns.

For $r=d+1$, the same estimate bounds the number of relative facets of a bounded polytope projecting exactly and linearly onto a given real polytope in dimension $d$. One may take $n$ to count vertices or facets of the input, separately. The saving is positive and extremely small. The general $O_d(\sqrt n)$ upper bound is left open. The argument gives no efficient factorization algorithm or bit bound.

## Source questions

- [Kwan, Sauermann and Zhao, §13](https://arxiv.org/pdf/2006.08836#page=30) ask whether the maximum is $o(n)$ for every fixed dimension at least three. They also ask for a square-root bound. This result settles the sublinear question.
- [Shitov, Conjecture 6.3](https://www.mathnet.ru/php/getFT.phtml?jrnid=im&option_lang=eng&paperid=8698&what=fullteng#page=10) counts facets. The result covers this conjecture over the reals.
- [The earlier planar preprint](https://doi.org/10.5281/zenodo.25666351) gives the stronger square-root estimate in dimension two. Its sources are unchanged. Its rank-three construction enters the special spatial results below.

## Reading the proof

All names in the table start in the namespace `FixedXC`.

| Claim | Lean declaration |
| --- | --- |
| Uniform small fraction of either input count, written with explicit quantifiers | [sublinear_projection](Lean/FixedXC/Questions.lean) |
| Uniform power savings and exact matrix product | [fixed_dimension_power, power_factorization](Lean/FixedXC/Power.lean) |
| Distinct geometric facets and an exact linear projection | [power_geometric_projection, power_vertex_projection](Lean/FixedXC/GeometricFacets.lean) |
| Agreement of the geometric and bounded-inequality models | [geometric_extension_iff](Lean/FixedXC/GeometricLift.lean) |
| Full-dimensional examples with $n$ vertices requiring $2\sqrt{dn}-d-1$ inequalities | [full_dimensional_lower](Lean/FixedXC/DimensionBounds.lean) |
| Weakly oriented spatial lists, including zero determinants | [Spatial.weak_bound](Lean/FixedXC/SpatialWeak.lean) |
| A necessary and sufficient two-endpoint condition at full rank | [Spatial.split_iff_signs](Lean/FixedXC/SpatialWeakIff.lean) |
| Finite sums of oriented pieces with an exceptional part | [Spatial.rectangle_extension](Lean/FixedXC/SpatialWeakRectangle.lean) |
| A three-dimensional family separating chart counts from actual extension size | [Spatial.Grid.separation_full](Lean/FixedXC/GridSeparation.lean) |
| Samples of the moment curve in any dimension with any fixed multiplicative gap | [Direct.moment_adjacent](Lean/FixedXC/RapidDirect.lean), [Direct.moment_range](Lean/FixedXC/RapidDirectLower.lean) |

A short proof of sublinearity is available through [FixedRank](Lean/FixedXC/FixedRank.lean). The power proof instead extracts a fixed number of groups whose sizes are proportional to the input. Start at [Saving](Lean/FixedXC/Saving.lean) and [Recursion](Lean/FixedXC/Recursion.lean). The common coordinate system comes from [BucketChart](Lean/FixedXC/BucketChart.lean) and [GuardedSplit](Lean/FixedXC/GuardedSplit.lean). The step that shares coefficients across different rows uses [WideLabel](Lean/FixedXC/WideLabel.lean), [Peak](Lean/FixedXC/Peak.lean) and [Receiver](Lean/FixedXC/Receiver.lean). [LinearHash](Lean/FixedXC/LinearHash.lean) separates all changing children of a node at once. [Layout](Lean/FixedXC/Layout.lean) converts the resulting partitions into one fixed set of nonnegative generators.

## Finite versus adaptive dictionaries

This part applies Chapter 7 of Xu and Wang, [*Structural Competition in Computation*](https://doi.org/10.5281/zenodo.25578336), and addresses the rate question of §10.9 for a different family of readouts. Each dictionary has $w$ columns in the unit cube and coefficients in $[0,2]^w$. For the optimal error $W_j$ in the supremum norm, each target can select one of at most $j$ dictionaries. These are optimization results with a fixed definition of strategy. They make no assertion about arbitrary changes of the strategy class.

- [Adjacent budgets](Lean/FixedXC/Gap.lean) can differ strictly at every positive pair $w,j$, already with rank cap three. The strict difference persists on an open neighbourhood of the witness.
- For a nonempty compact convex target in the unit cube with linear span of dimension $s$, [some finite menu is exact](Lean/FixedXC/MenuThreshold.lean) precisely for $w\ge s$. At $1\le w<s$, [the error has order](Lean/FixedXC/LibraryRate.lean) $j^{-1/(s-w)}$ with constants depending on the target and width. The least size of a [finite witness](Lean/FixedXC/FiniteWitness.lean) to strictly positive error is $jw+1$.
- [Taking the convex hull of a matrix's columns](Lean/FixedXC/MenuProfile.lean) preserves the entire one-dictionary error curve. The finite-attainment threshold on the convex hull is the matrix rank. A finite witness can use points of the hull outside the original sample.
- At fixed width equal to the span dimension $s\ge 3$, [the exact menu size can be arbitrarily large](Lean/FixedXC/LongMenus.lean) as the ambient dimension grows.

The proof of the unrestricted power bound counts a single fixed dictionary. Its internal choices do not by themselves imply a strict menu advantage. The menu theorems use `StructureCompetition.Basic` and `StructureCompetition.MenuError` through the normalized dictionary model of PolygonXC. The [proof dependency audit](Lean/Audit.lean) checks the paths to the book's inequalities and to `tendsto_W_atTop`.

## Reproduction

To reproduce the article, change to `Paper`, set `SOURCE_DATE_EPOCH=1798354800` and `FORCE_SOURCE_DATE=1` in the environment, then run `pdflatex -no-shell-escape fixed-dimension.tex` three times. The vector figure is embedded in the source. Identical PDF bytes may require the same TeX distribution and fonts.

Keep the three project directories `FixedXC`, `PolygonXC` and `StructureCompetition` side by side. Starting in `FixedXC`, use Python 3.10 or later and the pinned Lean toolchain.

```sh
python3 -B Verification/check_report.py
python3 -B Verification/power-example.py
python3 -B Verification/grid-example.py
cd Lean
lake exe cache get
lake build FixedXC
lake env lean --trust=0 -j1 -DwarningAsError=true Audit.lean
python3 -B verify.py --fresh
```

The first command checks recorded source hashes and log consistency. The last command rebuilds into an empty directory, checks each imported project declaration and the specified dependency paths, and runs both local and fresh kernel replays. With an existing cache one can instead supply the verifier with `--packages /path/to/.lake/packages`. The root manifest pins the git dependencies. The script checks their revisions and tracked working files.

[Verification log](Verification/verify.log) · [Source hashes](Verification/sources.sha256) · [Exact examples](Verification/examples.txt) · [Power review](Verification/power-audit.md) · [Menu and geometry review](Verification/menu-geometry-review.md) · [Grid review](Verification/grid-review.md)

The verified import closure contains 125 FixedXC modules, 39 PolygonXC modules and two StructureCompetition modules. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. In the audit, 2,135 declarations include 1,570 theorem constants. There are 45 printed endpoints and 301 required dependency paths. The arithmetic examples are supplementary. Lean proofs do not call their scripts.

The bounded formulation in [Slice](Lean/FixedXC/Slice.lean) generalizes the planar definition of the [Formal Conjectures Authors](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjectures/Paper/PolygonExtensionComplexity.lean). [plane_iff](Lean/FixedXC/Questions.lean) checks agreement at dimension two. The applicable [Apache 2.0 license](../PolygonXC/LICENSE-FormalConjectures) is retained.

OpenAI models assisted with proof design and derivation, implementation, mathematical review, examples and writing. The source reviews are AI-assisted. No external human peer review is claimed.
