# Failure of the selection limit in the coin-line ReLU model

Minrui Xu · 15 December 2026 · companion to [Finite decisions in the coin-line ReLU model](https://doi.org/10.5281/zenodo.25085779).

[Zenodo v1](https://doi.org/10.5281/zenodo.25235939) · [PDF](O8-Parity.pdf) · [LaTeX](O8-Parity.tex) · [MAIS review thread](https://github.com/Math-for-AI-Safety/MAIS/issues/72#issuecomment-7733564471) · [ORCID](https://orcid.org/0009-0004-9123-7093)

The [release revision](https://github.com/nuodeng33/open-math-lean-studies/tree/9850588e4aadaa38de2275d075a3336fe865b832/NeuralNetworkResearch/MAIS-O8/Parity) contains the paper and verification sources. The paper cites the preceding verification snapshot. All three public downloads matched the [local SHA-256 values](evidence/SHA256SUMS). The extracted archive passed its exact arithmetic replay, standalone build and 53-theorem audit. The [repository build](evidence/full-build.txt) completed 3,321 jobs with two pre-existing O5 linter warnings in MAISSelectionFace and MAISSelectionScaleGap.

## Claim and limits

At width one, length 827 and diversity 255499169/1017554298, for every sufficiently small fixed positive step, the even and odd limits of the unconditioned strict-probe probability exist for every positive Gaussian scale. The even limit is larger for sufficiently small scales. The two limits can coincide only on a discrete subset of positive scales. The construction gives no numerical step or scale threshold. It leaves classification and evaluation at other parameters open. In particular, it gives no general multirow law. The [original problem](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/open-problems/MAIS-O8.md) uses the [simultaneous fixed-step rule](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/agendas/A8/MAIS-A8.tex#L268).

## Reproduction

Python 3.10+ standard library and Lean 4.24.0. Use LF line endings for matching source hashes. In the standalone archive, run from the directory containing lakefile.toml.

~~~sh
python -I -B verify_o8_length_827.py
lake build
python audit.py
~~~

For a repository checkout, use the pinned revision and run the following from the repository root with Lean 4.24.0 on PATH.

~~~sh
cd NeuralNetworkResearch/MAIS-O8/Parity
python -I -B verify_o8_length_827.py
python audit.py
cd ../../Formal
lake exe cache get
lake build
~~~

The repository uses the existing MAISO8 library. The standalone archive uses standalone.toml renamed to lakefile.toml and only the five files under Formal/MAISO8. None import mathlib. The historical zero-diversity project is outside this check. The kernel replay builds new objects in a temporary directory, using --trust=0 -j1. It then queries all 53 top-level theorem declarations and rejects unexpected axioms or missing or duplicate reports. See evidence/axioms.txt for the toolchain, source hashes and output.

## Verification map

| Paper | Evidence | Boundary |
| --- | --- | --- |
| Sections 2 and 5 | Length827Grid, Python check_data, contact, isolate and persistent | Lean checks the sums, arithmetic and residues. Python exhausts the competing top directions and probe-tied persistent cases. Exhaustiveness uses the orientation and monotonicity arguments in the text. |
| Section 3 | Length827Trap and Length827Bridge, Python trap | Exact homogeneous integer inequalities, including weak decisions on the cuts. The coordinate scale is one million. |
| Section 3 | Length827Orbit | The strict mask gives an orbit alternating between the two polygons at all paired times for the limiting map (3). The perturbation to the true logistic map requires the classical small-amplitude estimates. |
| Section 4 | Length827Grid.guard and Python guard | Arithmetic of the full-mask test. The orbit localization and propagation are classical. The optional projected bound printed by Python is not needed in Theorem 1. |
| Appendix B | ContactEncoding | Finite word coding under explicit hypotheses. The valuation argument, semialgebraic reduction and compactness are classical. |

The probability comparison requires more than a trapped orbit. Appendix C compares actual and limiting transverse areas, including at the support edge. Section 5 compares the two phase masses and bounds the remaining visible endpoints. These and the earlier [endpoint and alternation inputs](https://github.com/nuodeng33/open-math-lean-studies/tree/bbdd9c06c0875b59d29f57048d1d4093488d812f/NeuralNetworkResearch/MAIS-O8) are mathematical arguments. Theorem 1 has not been checked end to end in Lean. The paper discloses AI assistance.
