# TR-10 · v1 release

[Minrui Xu](https://orcid.org/0009-0004-9123-7093). *A counterexample to border Comon's conjecture at minimal border rank*. Zenodo preprint, 26 December 2026. [doi:10.5281/zenodo.25659580](https://doi.org/10.5281/zenodo.25659580). Licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The [public record](https://zenodo.org/records/25659580) contains the PDF, a standalone LaTeX file and the complete reproduction archive. All three files were downloaded from the public record and matched the local release files byte for byte on 26 December 2026. DataCite identifies this version as a preprint.

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| [TR-10-source-v1.zip](https://zenodo.org/records/25659580/files/TR-10-source-v1.zip?download=1) | 3235769 | `46f753a509860f5784a37afc4fbdebeb64cf354acc466560ffad35d597e34c98` |
| [tr10.pdf](https://zenodo.org/records/25659580/files/tr10.pdf?download=1) | 490655 | `67e03c547c55a01811034f439a78665d6338141e87ab1bb8bca078bd09035aff` |
| [tr10.tex](https://zenodo.org/records/25659580/files/tr10.tex?download=1) | 105273 | `d7f5b5f4b138632a13d0d626b215277807f2b15fbfe270159e7645161410dba5` |

With all three files in one directory, save [SHA256SUMS](SHA256SUMS) there and run `sha256sum --check SHA256SUMS`. For independent verification, see the [pinned source](https://github.com/nuodeng33/open-math-lean-studies/tree/5426d63df8a6c18c9a47e2b3f93296ef161102e6/TensorFrontiers) and [Lean 4.37.1 verification record](https://github.com/nuodeng33/open-math-lean-studies/tree/5426d63df8a6c18c9a47e2b3f93296ef161102e6/TensorFrontiers/Verification).

[Lean 4.32.0 compatibility package](Clopen/README.md) · [OP-00127](https://clopen.solutions/OP-00127/)

## Scope

The [Clopen announcement](https://clopen.solutions/submissions/a-counterexample-to-border-comons-conjecture-at-minimal-border-rank/v1/) records a disproof claim for OP-00127. At publication the paper carried the AI-Verified badge and the Lean verification passed, including kernel replay and three additional checkers. The platform reported that the automated reading of `TensorFrontiers.TR10.answer` could not be completed. Fidelity to the problem statement remained unconfirmed. See the [statement comparison](../Verification/scope.md) for the source review.

Theorem 1.1 gives a negative answer for concise complex symmetric cubics of every dimension at least 9215. The ordinary border rank equals the first flattening rank. The paper leaves the precise symmetric border rank and the smallest counterexample dimension open. It discusses [earlier work on the nonminimal case](https://doi.org/10.5281/zenodo.25287230).

The author filed [OpenProblemsInNLA #484](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/484) to report the solution and request review. The submission includes the limits of the result, the Lean checks and the role of [Xu and Wang’s monograph](https://doi.org/10.5281/zenodo.25578336). Proposition 7.1 enters the finite dictionary comparison in Corollary 11.1. The rank separation has an independent proof.

OpenAI models assisted with derivations, code, writing and source reviews. The local checks and issue submission do not imply independent human peer review or acceptance by the catalog.
