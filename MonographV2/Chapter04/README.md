# Chapter 4 · Joint density

These checkpoints address the published first edition, pages 67–83. All three scalar distances use one target in the Euclidean space of 33 real coefficients.

| Scope | Checked statements |
| --- | --- |
| §4.1 | [SixRows](Lean/Ch4/SixRows.lean) defines the linear span of all products from the recovered space U. The dimension of U² is twelve and that of V is six. The theorem `six_coordinates` gives the unique six coefficients modulo V, including at h = 0. |
| §§4.1–4.5 | [PairLaurent.Main](Lean/PairLaurent/Main.lean) connects the B quotient and the unique monic square root for C to the two joint closures. The degree caps apply before closure. |
| §4.2 | [TrueCharts](Lean/Ch4/TrueCharts.lean) identifies the closures of the exact-degree circuit image, the three real histories and the full weight images. The pointwise minimum uses the explicit affine games. [Cone](Lean/Ch4/Cone.lean) and [Maximum](Lean/Ch4/Maximum.lean) prove homogeneity, the Lipschitz estimate, attainment, density of exact-degree unit vectors and the equivalence between zero worst error and the degree-32 boundary. |
| §4.2 | [Alternatives](Lean/Ch4/Alternatives.lean) exhausts the fifth gate of a 24+8 history. The 16+8 alternative keeps its own closed image. [Triple](Lean/Ch4/Triple.lean) derives the logarithmic constraints for the same centered monic octic and the overlap obstruction. |
| §4.2 | [ShortFactor](Lean/Ch4/ShortFactor.lean) proves the split into the two pair closures, keeps the original monic octic in the scalar identity, and derives the overlap condition after taking closure. |
| §4.5 | [Singular](Lean/Ch4/Singular.lean) uses the variational definition of the smaller singular value. [Fixed](Lean/Ch4/Fixed.lean) and [Regular](Lean/Ch4/Regular.lean) sandwich the joint distance and the distance with prescribed V and D between positive multiples of the regular residual. |
| §4.6 | [Uniform](Lean/Ch4/Uniform.lean) proves the two-sided estimate for all compact sets of centered monic pairs. [Sharp](Lean/Ch4/Sharp.lean) gives the example with h = 1 and proves failure of every larger exponent on one compact set. |
| Proposition 4.6 | [Projection](Lean/Ch4/Projection.lean) proves the closed union identity and the maximum projection formula for the actual compactified eight-plane families. [PolynomialAvoid](Lean/Ch4/PolynomialAvoid.lean) and [Comparison](Lean/Ch4/Comparison.lean) prove the comparison of worst unit errors after the exceptional histories are restored. |
| §4.7 | [TaylorSphereLimits](Lean/DropUnion/TaylorSphereLimits.lean) uses the three verified local inverses and the low Taylor determinants to put the sphere in each of the three degree-drop loci and their frame families. |
| §4.7 | [DropSphere](Lean/Ch4/DropSphere.lean), [Projective](Lean/Ch4/Projective.lean) and [DropPlanes](Lean/Ch4/DropPlanes.lean) identify the family with real projective 24-space, prove that its sphere map is a covering with exactly two points in each fiber and recover every plane Π₆ + span P for P in Π₃₁ outside Π₆. |

The [coverage equivalences](Lean/Ch4/Dense.lean) identify coverage by the actual limiting planes with zero joint worst error and the degree-32 boundary. The filling implications, the parity of the B degree and the exact value of the same-degree boundary remain open in this packet.

## What the two B estimates measure

The estimates use the maximum of the Euclidean norms of the two coefficient errors. Their common infimum ranges over real five-product programs with one pair of readouts. The degree caps apply to those readouts before closure. Only the target pairs have to be centered and monic. The upper bound at a regular prefix even preserves the prefix and the second readout.

For the uniform estimate, the residual first corrects row 15 of the degree-20 polynomial. The measurement of joint error still uses the original target. The three minors carry their Euclidean norm. [BFinite](Lean/Ch4/BFinite.lean) handles angular parameters with the denominator separated from zero. [Reciprocal](Lean/Ch4/Reciprocal.lean) gives algebraic repairs at the two poles. [Bounds](Lean/Ch4/Bounds.lean) makes the constants uniform by compactness, and [Projected](Lean/Ch4/Projected.lean) controls the change of the minors after correcting the two linear equations. The proof uses exact elimination of the mixed equation in the reciprocal chart.

## Sources and evidence

The [manifest](Evidence/manifest.json) records 425 sources. The packet includes 266 local sources. The other 159 come from the repository, with 89 under [Monograph/Legacy4371](../../Monograph/Legacy4371) and 70 under [StructureCompetition/Lean](../../StructureCompetition/Lean).

Fifty-five modules carry new strict elaboration and independent kernel records. The other 370 entries identify reused dependencies and exact source restorations. Following the refactor of the smooth matrix inverse, six already checked modules retained identical sources, objects and direct dependency artifacts. The combined audit checks their declarations in the updated environment. A reused binary is linked to its source through the recorded hash. Binary identity across platforms is not required for a clean rebuild. Empty elaboration transcripts indicate successful silent Lean invocations. The corresponding exit codes and the separate kernel transcripts are recorded in the manifest.

The declaration audits include [joint density](Evidence/Joint.lean), [Laurent coefficients and Taylor limits](Evidence/LaurentTaylor.lean), [B data and recovery](Evidence/BData.lean) and [the coefficient estimates and coverage](Evidence/Affine.lean). They cover 963 declarations across 57 modules, with 755 theorem constants including generated declarations. A separate import-only module is audited to have zero declarations. Each dependency list is compared with the matching printed axiom report. Permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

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

Use `--packages` for another directory containing the same dependency checkouts. When this packet is kept separately, pass `--repository` with the root of a matching repository. The build stages the source graph in a temporary directory, checks the strict Lean options, runs the declaration audits and replays project modules individually using `leanchecker -v`.


The rebuild verifies the declaration-free import file during the audit. Each remaining module is replayed by its full name. This avoids submitting entire large libraries to one checker process.
