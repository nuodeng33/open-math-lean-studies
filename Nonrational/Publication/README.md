# Thirteen vertices suffice for a nonrational four-polytope

[Minrui Xu](https://orcid.org/0009-0004-9123-7093) · Preprint v1 · 2026-12-27 · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

[Version DOI 10.5281/zenodo.25666451](https://doi.org/10.5281/zenodo.25666451) · [Preprint](../Paper/thirteen.pdf) · [Source snapshot](https://github.com/nuodeng33/open-math-lean-studies/tree/467164d3384708f5b13c7c861f56a79a92dd2355/Nonrational) · [Status report](https://github.com/google-deepmind/formal-conjectures/issues/12316)

The upper variant is answered by a 13-vertex example. The least count remains between 11 and 13 using the known lower bound. Chapter 7 of Xu and Wang is used for labelled configurations and binary supports. The proof of nonrationality uses the field obstruction. The monograph is [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336).

## Public files

| File | SHA-256 |
| --- | --- |
| [thirteen.pdf](https://zenodo.org/records/25666451/files/thirteen.pdf?download=1) | `0f02db7b98baa829b7bf0d4ce08e172ed6f103df1bc6b34d3d71b9491757ed5e` |
| [thirteen.tex](https://zenodo.org/records/25666451/files/thirteen.tex?download=1) | `74c852a72fa32758f6e62557c0cacb2bc87de39b56408b60f52fd27be23c61e9` |
| [Nonrational-source-v1.zip](https://zenodo.org/records/25666451/files/Nonrational-source-v1.zip?download=1) | `dce9ece40d9b610b5b7ea403f40b9fdf0874261d5d30e9eae97ba3563950804e` |

The downloaded files were compared byte for byte with the release copies. Both the TeX file and the copy inside the source ZIP produced the same PDF in the verification environment. The archive preserves the original terms of the reproduced upstream declarations. It includes the two imported book modules, and the pinned third-party dependencies are obtained separately.

## Verification

See [build and replay](../Verification/verify.log), [definition comparison](../Verification/target.json), and [source hashes](../Verification/sources.sha256). The source archive was also extracted in an isolated directory and successfully built with Lake. The standalone verification uses Lean 4.37.1 with --trust=0 followed by a full import replay with leanchecker --fresh. The axiom inventory is limited to propext, Classical.choice and Quot.sound.

A public ORCID work was checked against the version DOI and title. The upstream issue reports the result for review. It does not imply endorsement, a database status change, or registration with Palomar. No corresponding Clopen question was identified at release.

OpenAI models assisted with the proof development, computational checks, formalization, manuscript and source reviews. This is a preprint and the AI reviews do not constitute human peer review.

From a repository checkout, run python3 -B Nonrational/Publication/check_record.py to check the stored public records and source hashes. Give --downloads followed by a folder holding the three downloaded files to verify them and the internal archive manifest as well.
