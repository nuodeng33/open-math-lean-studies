# TR-19 · v1 release

[Minrui Xu](https://orcid.org/0009-0004-9123-7093). *Exact best rank-one approximation ratios for real tensors*. Zenodo preprint, 26 December 2026. [doi:10.5281/zenodo.25659620](https://doi.org/10.5281/zenodo.25659620). Licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The [public record](https://zenodo.org/records/25659620) contains the PDF, a standalone LaTeX file and the complete reproduction archive. All three files were downloaded from the public record and matched the local release files byte for byte on 26 December 2026. DataCite identifies this version as a preprint.

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| [TR-19-source-v1.zip](https://zenodo.org/records/25659620/files/TR-19-source-v1.zip?download=1) | 1091931 | `1c04b6b9f755314c7a703cb32624dc09fb6a3195476bc29d5890a47e246feffe` |
| [tr19.pdf](https://zenodo.org/records/25659620/files/tr19.pdf?download=1) | 533178 | `b56f6ce61a75aa6c4907ad3eb4bae76af98acd09f1316240d337bbd685ba8b7f` |
| [tr19.tex](https://zenodo.org/records/25659620/files/tr19.tex?download=1) | 134659 | `5ae4d928654dcccbc8a0fe1d772a3e7ab534123fc5fce9ffaff4191d0f1e240b` |

With all three files in one directory, save [SHA256SUMS](SHA256SUMS) there and run `sha256sum --check SHA256SUMS`. For independent verification, see the [pinned source](https://github.com/nuodeng33/open-math-lean-studies/tree/5a64c8609e4ea1d3e6c877152539b670daa7e941/TensorFrontiers) and [Lean 4.37.1 verification record](https://github.com/nuodeng33/open-math-lean-studies/tree/5a64c8609e4ea1d3e6c877152539b670daa7e941/TensorFrontiers/Verification).

[Lean 4.32.0 compatibility package](Clopen/README.md) · [OP-00131](https://clopen.solutions/OP-00131/)

## Scope

The [Clopen announcement](https://clopen.solutions/submissions/exact-best-rank-one-approximation-ratios-for-real-tensors/v1/) records the author's claim of a full resolution in the sense of an exact finite algebraic specification. The automated reviewers interpreted the registered problem more narrowly and classified the explicit families as partial progress. The platform reports a successful Lean build, kernel replay and independent checks. Matching the theorem to the intended scope of the problem is a separate judgment. See the [proof details and finite checks](../Verification/reader-notes.md).

Theorem 1.1 determines the ratio for every format by an exact finite calculation. The general branch has very large size bounds. Four small quadruples are covered by this rule without evaluating it. The result makes no claim of a practical closed formula in every format.

The author filed [OpenProblemsInNLA #485](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/485) to report the solution and request review. The submission includes the limits of the result, the Lean checks and the role of [Xu and Wang’s monograph](https://doi.org/10.5281/zenodo.25578336). The binary-mode classification enters the odd square slice argument. The proof for arbitrary dimensions calls the real projection library. The dictionary result uses Proposition 7.1.

OpenAI models assisted with derivations, code, writing and source reviews. The local checks and issue submission do not imply independent human peer review or acceptance by the catalog.
