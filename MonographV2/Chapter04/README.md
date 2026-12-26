# Chapter 4 · Joint density

These checkpoints address the published first edition, pages 67–83. All three scalar distances use one target in the Euclidean space of 33 real coefficients.

| Scope | Checked statements |
| --- | --- |
| §§4.1–4.5 | [PairLaurent.Main](Lean/PairLaurent/Main.lean) connects the B quotient and the unique monic square root for C to the two joint closures. The degree caps apply before closure. |
| §4.2 | [TrueCharts](Lean/Ch4/TrueCharts.lean) identifies the closures of the exact-degree circuit image, the three real histories and the full weight images. The pointwise minimum uses the explicit affine games. [Cone](Lean/Ch4/Cone.lean) and [Maximum](Lean/Ch4/Maximum.lean) prove homogeneity, the Lipschitz estimate, attainment, density of exact-degree unit vectors and the equivalence between zero worst error and the degree-32 boundary. |
| §4.2 | [Alternatives](Lean/Ch4/Alternatives.lean) exhausts the fifth gate of a 24+8 history. The 16+8 alternative keeps its own closed image. [Triple](Lean/Ch4/Triple.lean) derives the logarithmic constraints for the same centered monic octic and the overlap obstruction. |
| Proposition 4.6 | [Projection](Lean/Ch4/Projection.lean) proves the closed union identity and the maximum projection formula for the actual compactified eight-plane families. [PolynomialAvoid](Lean/Ch4/PolynomialAvoid.lean) and [Comparison](Lean/Ch4/Comparison.lean) prove the comparison of worst unit errors after the exceptional histories are restored. |
| §4.7 | [TaylorSphereLimits](Lean/DropUnion/TaylorSphereLimits.lean) uses the three verified local inverses and the low Taylor determinants to put the sphere in each of the three degree-drop loci and their frame families. |

This packet leaves the filling implications, the parity of the B degree and the exact value of the same-degree boundary open. It makes no claim of whole-chapter completion.

## Sources and evidence

The [manifest](Evidence/manifest.json) records 384 sources. The packet includes 225 local sources. The other 159 come from the repository, with 89 under [Monograph/Legacy4371](../../Monograph/Legacy4371) and 70 under [StructureCompetition/Lean](../../StructureCompetition/Lean).

Fourteen modules carry new strict elaboration and independent kernel records. The other 370 entries identify reused dependencies and exact source restorations. A reused binary is linked to its source through the recorded hash. Binary identity across platforms is not required for a clean rebuild. Empty elaboration transcripts indicate successful silent Lean invocations. The corresponding exit codes and the separate kernel transcripts are recorded in the manifest.

The [joint audit](Evidence/Joint.lean) and the [Laurent and Taylor audit](Evidence/LaurentTaylor.lean) cover 296 declarations in 16 modules, including two supporting circuit-output modules. The 244 theorem constants include generated declarations. Each declaration has a dependency record and an explicit axiom report. Permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Verification

From this directory, run the following commands with Python 3.10 or later.

```sh
python -B replay.py
python -B test_replay.py
```

A clean build requires the toolchain and installed package checkouts specified by the repository's `StructureCompetition/Lean` project. Run the following command once the pinned Mathlib cache is present.

```sh
python -B replay.py --build
```

Use `--packages` for another directory containing the same dependency checkouts. When this packet is kept separately, pass `--repository` with the root of a matching repository. The build stages the source graph in a temporary directory, checks the strict Lean options, runs the declaration audits and replays project modules using `leanchecker -v`.
