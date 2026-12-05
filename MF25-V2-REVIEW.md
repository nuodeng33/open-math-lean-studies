# MF-25 v2 — Review and verification scope

This index addresses the three checks identified in [OpenProblemsInNLA issue #406](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/406#issuecomment-7429336891). It does not alter the manuscript or any theorem. Degree-32 same-degree density remains open.

## Immutable source and statement

- [Version 2 preprint](https://doi.org/10.5281/zenodo.24690891).
- [Pinned source and reproduction files](https://github.com/nuodeng33/open-math-lean-studies/tree/f9a29f6b804ae5a03f105dfb6c8f448d879fd647/MultiplicationBudget/degree30) at commit `f9a29f6b804ae5a03f105dfb6c8f448d879fd647`.
- [MF-25 problem definition](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md#problem-statement).

The model starts with the real linear span of 1 and X, allows arbitrary real linear combinations for free, and charges one gate for multiplying two available polynomials. See [`Computes`](https://github.com/nuodeng33/open-math-lean-studies/blob/f9a29f6b804ae5a03f105dfb6c8f448d879fd647/MatrixFormal/MatrixCertificates/MultiplicationDegree.lean) and [`inputs`](https://github.com/nuodeng33/open-math-lean-studies/blob/f9a29f6b804ae5a03f105dfb6c8f448d879fd647/MatrixFormal/MatrixCertificates/MultiplicationScaling.lean). The exact-degree output set [`Upper.coefficientOutputs`](https://github.com/nuodeng33/open-math-lean-studies/blob/f9a29f6b804ae5a03f105dfb6c8f448d879fd647/MatrixFormal/MatrixCertificates/MultiplicationUpper.lean) requires a polynomial of degree exactly r computed using at most six gates. [`SixDenseAt` and `dSix`](https://github.com/nuodeng33/open-math-lean-studies/blob/f9a29f6b804ae5a03f105dfb6c8f448d879fd647/MatrixFormal/MatrixCertificates/MultiplicationDichotomy.lean) take the ordinary Euclidean closure in the finite real coefficient space and the supremum of the admissible natural degrees, respectively. A theorem about the full-output closure is not substituted for this fixed-degree statement.

## Three checks

| Check | Pinned theorem and evidence |
| --- | --- |
| All-target real construction at degree 30 | [`six_products_cover_degree_thirty` and `minimal_cost_degree_thirty`](https://github.com/nuodeng33/open-math-lean-studies/blob/f9a29f6b804ae5a03f105dfb6c8f448d879fd647/MatrixFormal/MatrixCertificates/Degree30Result.lean): for every real polynomial p with natural degree 30, six products suffice and are necessary. [`coverage_from_chart`](https://github.com/nuodeng33/open-math-lean-studies/blob/f9a29f6b804ae5a03f105dfb6c8f448d879fd647/MatrixFormal/MatrixCertificates/Degree30Conclusion.lean) extends the certified local chart by free rescaling. [Exact certificate replay](https://github.com/nuodeng33/open-math-lean-studies/blob/f9a29f6b804ae5a03f105dfb6c8f448d879fd647/MultiplicationBudget/degree30/verify.py). |
| Degree-31 exclusion | [`no_degree_31_at_most_six`](https://github.com/nuodeng33/open-math-lean-studies/blob/f9a29f6b804ae5a03f105dfb6c8f448d879fd647/MatrixFormal/MatrixCertificates/MultiplicationDegree.lean) excludes degree 31 with at most six products; [`minimal_cost_degree_thirty_one`](https://github.com/nuodeng33/open-math-lean-studies/blob/f9a29f6b804ae5a03f105dfb6c8f448d879fd647/MatrixFormal/MatrixCertificates/Degree31Result.lean) proves exact cost seven for every real degree-31 polynomial; [`not_six_dense_at_thirty_one`](https://github.com/nuodeng33/open-math-lean-studies/blob/f9a29f6b804ae5a03f105dfb6c8f448d879fd647/MatrixFormal/MatrixCertificates/MultiplicationDichotomy.lean) derives failure of same-degree density from the empty output set. |
| Exact scope of the pinned Lean theorem | [`dSix_eq_thirty_or_thirty_two`](https://github.com/nuodeng33/open-math-lean-studies/blob/f9a29f6b804ae5a03f105dfb6c8f448d879fd647/MatrixFormal/MatrixCertificates/MultiplicationDichotomy.lean) proves `dSix = 30 ∨ dSix = 32`, using exact degree-30 coverage, the degree-31 exclusion and [`Upper.fails_same_degree_density`](https://github.com/nuodeng33/open-math-lean-studies/blob/f9a29f6b804ae5a03f105dfb6c8f448d879fd647/MatrixFormal/MatrixCertificates/MultiplicationUpper.lean) for every degree greater than 32. Neither individual alternative is asserted. |

## Build and axiom audit

The pinned v2 snapshot passed [GitHub Actions run 46467245569](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/46467245569), including exact-arithmetic certificate replay and the complete MatrixFormal Lean build ([job log](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/46467245569/job/142038477100)). The build log records 3324 completed build jobs. Its actual `#print axioms` output for each of the following declarations lists exactly `[propext, Classical.choice, Quot.sound]`, with no `sorryAx` dependency:

- `MultiplicationBudget.six_products_cover_degree_thirty`
- `MultiplicationBudget.minimal_cost_degree_thirty`
- `MultiplicationBudget.minimal_cost_degree_thirty_one`
- `MultiplicationBudget.Upper.fails_same_degree_density`
- `MultiplicationBudget.dSix_eq_thirty_or_thirty_two`

To reproduce using the [pinned Lean toolchain](https://github.com/nuodeng33/open-math-lean-studies/blob/f9a29f6b804ae5a03f105dfb6c8f448d879fd647/MatrixFormal/lean-toolchain) and [workflow](https://github.com/nuodeng33/open-math-lean-studies/blob/f9a29f6b804ae5a03f105dfb6c8f448d879fd647/.github/workflows/verify.yml), check out the full commit above and run `python3 MultiplicationBudget/degree30/verify.py`, followed by the MatrixFormal build as specified by the workflow. The workflow builds the large certificate modules in bounded batches. The historical successful run applies to the pinned proof snapshot, not to arbitrary later changes.

## Independent verification scope

The separate [Degree30Result package](https://github.com/nuodeng33/polynomial-cost-independent-verification/tree/fb84723a157506c7f761922de6ea0f5bfda2e7da/Degree30Result) is pinned to `fb84723a157506c7f761922de6ea0f5bfda2e7da` and ported from the v2 snapshot. Its [challenge](https://github.com/nuodeng33/polynomial-cost-independent-verification/blob/fb84723a157506c7f761922de6ea0f5bfda2e7da/Degree30Result/Challenge.lean) and [Comparator configuration](https://github.com/nuodeng33/polynomial-cost-independent-verification/blob/fb84723a157506c7f761922de6ea0f5bfda2e7da/Degree30Result/comparator.json) expose **only** `MultiplicationBudget.minimal_cost_degree_thirty` as the compared theorem. The [complete solution](https://github.com/nuodeng33/polynomial-cost-independent-verification/blob/fb84723a157506c7f761922de6ea0f5bfda2e7da/Degree30Result/Solution.lean) includes `no_degree_31_at_most_six` as a dependency of the degree-30 lower bound, but neither that exclusion nor the full dichotomy is separately exposed as a Comparator target.

The [degree-30 Palomar preflight verification job](https://github.com/nuodeng33/polynomial-cost-independent-verification/actions/runs/47177329753/job/144506842582) succeeded. Its overall workflow also includes a separate Taylor32 verification job, which did not succeed in that run. This is not a claim of independent verification of the full MF-25 dichotomy or of Taylor32 by that preflight. The main v2 Lean build and its audit cover the dichotomy directly.

The distinct ambient Euclidean and real Zariski closure results are in [Degree31AmbientClosure.lean](https://github.com/nuodeng33/open-math-lean-studies/blob/f9a29f6b804ae5a03f105dfb6c8f448d879fd647/MatrixFormal/MatrixCertificates/Degree31AmbientClosure.lean). The preprint acknowledges earlier complex ambient-closure work and does not claim priority for the real Zariski implication. This index concerns the same-degree MF-25 update only.

AI assistance was used in research, formalization, and drafting.
