# The extension complexity of polygons is of square-root order in the worst case

[Minrui Xu](https://orcid.org/0009-0004-9123-7093) · Preprint v1 · 2026-12-27 · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

[Version DOI 10.5281/zenodo.25666351](https://doi.org/10.5281/zenodo.25666351) · [Preprint](../Paper/polygons.pdf) · [Source snapshot](https://github.com/nuodeng33/open-math-lean-studies/tree/fb39ea540f57f26c4fd22ac386cad83e9af86ec9/PolygonXC) · [Status report](https://github.com/google-deepmind/formal-conjectures/issues/12315)

Every convex polygon on n vertices has linear extension complexity at most 168√n + 6. The proof determines the worst-case order for dimension two. Chapter 7 of Xu and Wang gives the menu framework for the separate matrix and compact-curve results. The monograph is [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336).

## Public files

| File | SHA-256 |
| --- | --- |
| [polygons.pdf](https://zenodo.org/records/25666351/files/polygons.pdf?download=1) | `fbc9833c7bd42ca0bda8a36ab9e0ae6ae6945748bc0931834008b6c97977e847` |
| [polygons.tex](https://zenodo.org/records/25666351/files/polygons.tex?download=1) | `826f879d6e97edf5b6082c91fe7553addeb7817196d53d0d36817e90d38887fc` |
| [PolygonXC-source-v1.zip](https://zenodo.org/records/25666351/files/PolygonXC-source-v1.zip?download=1) | `291ec4f1e72cfa493f0e847cc4a461b1edbffc1adac9f3630f98235ce0548387` |

The downloaded files were compared byte for byte with the release copies. Both the TeX file and the copy inside the source ZIP produced the same PDF in the verification environment. The archive preserves the original terms of the reproduced upstream declarations. It includes the two imported book modules, and the pinned third-party dependencies are obtained separately.

## Verification

See [build and replay](../Verification/verify.log), [definition comparison](../Verification/target.json), and [source hashes](../Verification/sources.sha256). The source archive was also extracted in an isolated directory and successfully built with Lake. The standalone verification uses Lean 4.37.1 with --trust=0 followed by a full import replay with leanchecker --fresh. The axiom inventory is limited to propext, Classical.choice and Quot.sound.

A public ORCID work was checked against the version DOI and title. The upstream issue reports the result for review. It does not imply endorsement, a database status change, or registration with Palomar. No corresponding Clopen question was identified at release.

OpenAI models assisted with the proof development, computational checks, formalization, manuscript and source reviews. This is a preprint and the AI reviews do not constitute human peer review.

From a repository checkout, run python3 -B PolygonXC/Publication/check_record.py to check the stored public records and source hashes. Give --downloads followed by a folder holding the three downloaded files to verify them and the internal archive manifest as well.
