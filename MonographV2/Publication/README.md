# Structural Competition in Computation

*Multiplicative Complexity, Real Algebraic Geometry, and Adaptive Approximation*

[Minrui Xu](https://orcid.org/0009-0004-9123-7093) and [Zemao Wang](https://orcid.org/0009-0005-3548-9891) · Second edition · 28 December 2026 · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

Cite this edition with DOI [10.5281/zenodo.25709230](https://doi.org/10.5281/zenodo.25709230). The [Zenodo record](https://zenodo.org/records/25709230) contains the same PDF and source archive as this directory.

[Read the book (PDF, 310 pages)](Structural-Competition-in-Computation-v2.pdf) · [Download the sources and proof guide](Structural-Competition-in-Computation-v2-source.zip) · [File checksums](SHA256SUMS.txt)

The guide on pages 4–5 introduces the ten chapters. Page 6 identifies specific results with complete proofs. The verification index at the back connects statements in the text to Lean. The archive includes a copy of the PDF, the LaTeX sources, instructions for a reproducible build and a table of 3,246 selected declarations with permanent links.

## What changed since the [first edition](https://doi.org/10.5281/zenodo.25578336)

Chapter 3 combines the two pole counts to prove even generic degree for the original ordered B map on 33 parameters. It also gives a weighted family with at least nine distinct regular real preimages. The exact real density thresholds for six, seven and eight products remain open.

Chapter 10 checks all 21 pairs of seven marked positions in each of two examples. The local count theorem uses the same radius for both signs and all eleven counts in the 45 ordinary coefficient coordinates. See the [hypotheses and corrections](https://github.com/nuodeng33/open-math-lean-studies/blob/842df5cff43432a86a1e0f46f400ace4af3f8989/MonographV2/StatementIndex/Chapter10.md).

## Verification

The [Lean 4.37.1 proof directory](https://github.com/nuodeng33/open-math-lean-studies/tree/842df5cff43432a86a1e0f46f400ace4af3f8989/MonographV2) is fixed at commit `842df5cff43432a86a1e0f46f400ace4af3f8989`. The original builds, kernel checks and axiom lists are documented by proof group. The [combined review](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52239103168) ran 179 commands to check archived evidence against the sources, including tests for rejection of invalid evidence. Its [complete output](evidence.txt) and [run and artifact digests](GitHub.json) are preserved here.

To check the downloads from this directory, run `sha256sum -c SHA256SUMS.txt`. To repeat the combined review from the root of the proof checkout with Python 3.12, run

```sh
python3 -B MonographV2/check_all.py --test --jobs 4
```

To rebuild the book, extract the archive and follow its README. With the same Tectonic 0.17.0 resources, setting `SOURCE_DATE_EPOCH=1798416000` reproduces the distributed PDF byte for byte.
