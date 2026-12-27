# Power savings for nonnegative rank and extension complexity in fixed dimension

[Minrui Xu](https://orcid.org/0009-0004-9123-7093) · Preprint v1 · 2026-12-27 · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

[Version DOI 10.5281/zenodo.25680563](https://doi.org/10.5281/zenodo.25680563) · [Preprint](../Paper/fixed-dimension.pdf) · [Source snapshot](https://github.com/nuodeng33/open-math-lean-studies/tree/9e373dbd5c6b44b3d4686c328edf38ee426fd5c4/FixedXC) · [Follow-up on the planar issue](https://github.com/google-deepmind/formal-conjectures/issues/12315#issuecomment-8116238964)

For each fixed ordinary rank bound $r$, there is an exponent $0<\eta_r\le 1/2$ such that every nonnegative real matrix of rank at most $r$ with $n\ge1$ rows has nonnegative rank at most $2n^{1-\eta_r}$. For polytopes in any fixed dimension this yields a bounded extension of sublinear size measured either against the vertex count or against the relative facet count. A general higher-dimensional square-root bound is left open. Chapter 7 of Xu and Wang supplies the finite versus adaptive strategy framework for the dictionary theorems in Sections 14–16. The [dependency audit](../Lean/Audit.lean) checks that `FixedXC.Library.profile` uses the finite approximation theorem from [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336).

## Public files

| File | SHA-256 |
| --- | --- |
| [fixed-dimension.pdf](https://zenodo.org/records/25680563/files/fixed-dimension.pdf?download=1) | `a21de97c1c97c895ea3edb8fe00dc8deacb529b824a05005f8d5abb772c94efc` |
| [fixed-dimension.tex](https://zenodo.org/records/25680563/files/fixed-dimension.tex?download=1) | `5653a0352e336abcebf3b36850d620ea9eb9c1a4fc442e9777f6e0cbcd1dab74` |
| [FixedXC-source-v1.zip](https://zenodo.org/records/25680563/files/FixedXC-source-v1.zip?download=1) | `4b29c7b534915388ccb987d7daee0f6c4017d7827acb6a04c6668b0b0b875d58` |

The downloaded files were compared byte for byte with the release copies. Both the TeX file and the copy inside the source ZIP produced the same PDF in the verification environment. The archive preserves the original terms of the reproduced upstream declarations. It includes the 39 imported modules from PolygonXC and two from the book project, and the pinned third-party dependencies are obtained separately.

## Verification

See [build and replay](../Verification/verify.log), [statement checklist](../Verification/README.md), [manuscript review](../Verification/paper-review.md), and [source hashes](../Verification/sources.sha256). The source archive was also extracted in an isolated directory and successfully built with Lake. The standalone verification uses Lean 4.37.1 with `--trust=0` followed by a full import replay with `leanchecker --fresh`. The axiom inventory is limited to `propext`, `Classical.choice` and `Quot.sound`. The extracted build completed 5,757 Lake jobs. Its audit output matched the audit of the proof snapshot byte for byte.

A public ORCID work was checked against the version DOI and title. The comment on the planar issue distinguishes the higher-dimensional sublinear result from the general square-root question. It implies no endorsement or status change. No corresponding Clopen question was identified at release.

OpenAI models assisted with the proof development, computational checks, formalization, manuscript and source reviews. This is a preprint and the AI reviews do not constitute human peer review.

From a repository checkout, run `python3 -B FixedXC/Publication/check_record.py` to check the stored public records and source hashes. Give `--downloads` followed by a folder holding the three downloaded files to verify them and the internal archive manifest as well.
