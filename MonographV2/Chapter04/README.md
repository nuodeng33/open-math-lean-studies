# Chapter 4 · Joint density

The [statement guide](STATEMENTS.md) links each covered claim to its checked declarations. These checkpoints address the published first edition, pages 67–83. All three scalar distances use one target in the Euclidean space of 33 real coefficients.

| Scope | Checked statements |
| --- | --- |
| §4.1 | [SixRows](Lean/Ch4/SixRows.lean) defines the linear span of all products from the recovered space U. [LowProducts](Lean/Ch4/LowProducts.lean) proves that the old product space E² has dimension eight and contains H. [QuotientBasis](Lean/Ch4/QuotientBasis.lean) constructs the six displayed classes as a basis of the quotient. The dimension of U² is twelve and that of V is six. The theorem `six_coordinates` gives the unique six coefficients modulo V, including at h = 0. |
| §§4.1–4.5 | [PairLaurent.Main](Lean/PairLaurent/Main.lean) connects the B quotient and the unique monic square root for C to the two joint closures. The degree caps apply before closure. |
| §4.2 | [TrueCharts](Lean/Ch4/TrueCharts.lean) identifies the closures of the exact-degree circuit image, the three real histories and the full weight images. The pointwise minimum uses the explicit affine games. [Cone](Lean/Ch4/Cone.lean) and [Maximum](Lean/Ch4/Maximum.lean) prove homogeneity, the Lipschitz estimate, attainment, density of exact-degree unit vectors and the equivalence between zero worst error and the degree-32 boundary. |
| §4.2 | [Alternatives](Lean/Ch4/Alternatives.lean) exhausts the fifth gate of a 24+8 history. The 16+8 alternative keeps its own closed image. [Triple](Lean/Ch4/Triple.lean) derives the logarithmic constraints for the same centered monic octic and the overlap obstruction. |
| §4.2 | [ShortFactor](Lean/Ch4/ShortFactor.lean) proves the split into the two pair closures, keeps the original monic octic in the scalar identity, and derives the overlap condition after taking closure. |
| §§4.3–4.5 | [CutC](Lean/Ch4/CutC.lean) and [CutB](Lean/Ch4/CutB.lean) reduce each free real parameter to a finite sample set. [Samples](Lean/Ch4/Samples.lean) keeps all cuts and a representative inside each complementary interval. The proofs also treat the unbounded intervals, the identically zero polynomial, vanishing leading coefficients and degenerate quadratics. |
| §4.5 | [Singular](Lean/Ch4/Singular.lean) uses the variational definition of the smaller singular value. [Fixed](Lean/Ch4/Fixed.lean) and [Regular](Lean/Ch4/Regular.lean) sandwich the joint distance and the distance with prescribed V and D between positive multiples of the regular residual. |
| §4.6 | [Uniform](Lean/Ch4/Uniform.lean) proves the two-sided estimate for all compact sets of centered monic pairs. [Sharp](Lean/Ch4/Sharp.lean) gives the example with h = 1 and proves failure of every larger exponent on one compact set. |
| Proposition 4.6 | [Projection](Lean/Ch4/Projection.lean) proves the closed union identity and the maximum projection formula for the actual compactified eight-plane families. [PolynomialAvoid](Lean/Ch4/PolynomialAvoid.lean) and [Comparison](Lean/Ch4/Comparison.lean) prove the comparison of worst unit errors after the exceptional histories are restored. |
| §4.7 | [TaylorSphereLimits](Lean/DropUnion/TaylorSphereLimits.lean) uses the three verified local inverses and the low Taylor determinants to put the sphere in each of the three degree-drop loci and their frame families. |
| §4.7 | [DropSphere](Lean/Ch4/DropSphere.lean), [Projective](Lean/Ch4/Projective.lean) and [DropPlanes](Lean/Ch4/DropPlanes.lean) identify the family with real projective 24-space, prove that its sphere map is a covering with exactly two points in each fiber and recover every plane Π₆ + span P for P in Π₃₁ outside Π₆. |

The [fixed-target criterion](Lean/Ch4/GapCriterion.lean) characterizes a positive worst error by one exact-degree unit vector with a uniform projection deficit over all three actual limiting families. The [coverage equivalences](Lean/Ch4/Dense.lean) identify coverage by the actual limiting planes with zero joint worst error and the degree-32 boundary. The [conditional filling theorem](Lean/Ch4/Filling.lean) treats both the mod-two class of the framed sphere and the continuous extension of the actual unframed double cover. Either condition forces full coverage and an odd generic complex degree for chart B. The theorem does not decide whether a filling exists or assign an unconditional value to the degree or to the same-degree boundary.

The parity proof works directly with continuous perpendicular sections on the actual compact union. [RelativeSection](Lean/Ch4/RelativeSection.lean) shows that any subfamily of B zeros of the required parity can survive, preserving the prescribed values on the degree-drop set and the transverse germs at the remaining zeros. One may keep exactly N mod 2 zeros. If N is even this yields a nowhere-zero section. The odd case makes no assertion that every section must have a zero.

The finite-sampling statements work over the mathematical real numbers. They give an existence proof for a finite partition using polynomial roots. They make no computability assumption on arbitrary real inputs.

## The entire degree-drop flag

[CompleteFlag](Lean/Ch4/CompleteFlag.lean) constructs a regular inverse at X³² + X³¹ for each history. The 33-dimensional chart and its inverse have mutually inverse strict derivatives on a neighborhood of that target. At every point of that branch, the space after i products projects bijectively onto rows 0 through i+1 for i from zero through five. The integer preconditioners for the leading minors are checked by the Lean kernel against the original dyadic interval boxes. The [audit](Evidence/Flags.lean) includes the private arithmetic checks.

For every monic P of degree 31, [BranchCurve](Lean/Ch4/BranchCurve.lean) realizes X³² + t³¹ P(X/t) on the branch. Substitution of tX and division by t³¹ give P + tX³². With those very same parameters, [FlagSpaces](Lean/Ch4/FlagSpaces.lean) proves convergence of each earlier orthogonal projector to the degree cap. [FlagTerminal](Lean/Ch4/FlagTerminal.lean) proves convergence of the final projector to the plane Π₆ + span P. The theorem allows arbitrary low coefficients of P.

## The literal sphere and both filling conditions

[LiteralSphere](Lean/Ch4/LiteralSphere.lean) identifies the degree-drop sphere with the unit sphere of the 25 free coefficients. The [singular homology computation](Lean/TauCeti/AlgebraicTopology/Singular/Sphere.lean) then gives a unique nonzero degree-24 class with mod-two coefficients. Vanishing of its image is equivalent to the homology map being zero. Its survival is equivalent to injectivity of that map. For the unframed case the checked formulation uses the actual two-sheeted projection and the unit ball in the same 25 coordinates. An extension gives a nullhomotopy in the compact union.

The [physical audit](Evidence/Physical.lean) checks these statements and the [coefficient-space compatibility](Lean/Prop47FrameCoreCompatibility.lean). The [sphere audit](Evidence/TauSphere.lean) checks the homology input and the additional compatibility changes.

[FiniteHistory](Lean/Ch4/FiniteHistory.lean) gives the projection formula for any finite list of families of orthogonal projectors on any finite-dimensional real inner product space. Their ranks may differ. Every original space admits a readout with a nonzero top coefficient. Perturbing in that direction recovers exact-degree outputs before taking closure.

## The two obstructions

The [framed proof](Lean/Prop47NativeStiefelHomology.lean) uses the last-vector fiber in the real Stiefel manifold. Its integral Hurewicz class is primitive. The [coefficient kernel](Lean/Ch4/Primitive.lean) proves that it stays nonzero after reduction modulo two. The [unframed proof](Lean/Prop47OriginalUnframedPi.lean) treats an arbitrary orthogonal change of ordered frame on the boundary of the disk. [Dominance](Lean/Prop47Dominance.lean) translates both conclusions into statements about the actual eight readout weights in each of the three programs. The [disk audit](Evidence/Disk.lean) checks these statements and the compatibility with the original coordinate conventions.

## What the two B estimates measure

[ExactSingular](Lean/Ch4/ExactSingular.lean) proves the Frobenius distance formula for the smaller singular value. It supplies a nearest matrix of rank at most one, allows zero columns and proves the Lipschitz estimate with constant one.

The estimates use the maximum of the Euclidean norms of the two coefficient errors. Their common infimum ranges over real five-product programs with one pair of readouts. The degree caps apply to those readouts before closure. Only the target pairs have to be centered and monic. The upper bound at a regular prefix even preserves the prefix and the second readout.

For the uniform estimate, the residual first corrects row 15 of the degree-20 polynomial. The measurement of joint error still uses the original target. The three minors carry their Euclidean norm. [BFinite](Lean/Ch4/BFinite.lean) handles angular parameters with the denominator separated from zero. [Reciprocal](Lean/Ch4/Reciprocal.lean) gives algebraic repairs at the two poles. [Bounds](Lean/Ch4/Bounds.lean) makes the constants uniform by compactness, and [Projected](Lean/Ch4/Projected.lean) controls the change of the minors after correcting the two linear equations. The proof uses exact elimination of the mixed equation in the reciprocal chart.

## Sources and evidence

The [manifest](Evidence/manifest.json) records 1297 sources. The packet includes 1134 local sources. The other 163 come from the repository, with 93 under [Monograph/Legacy4371](../../Monograph/Legacy4371) and 70 under [StructureCompetition/Lean](../../StructureCompetition/Lean).

227 modules carry new strict elaboration and independent kernel records. The other 1070 entries identify reused dependencies and exact source restorations. Following the refactor of the smooth matrix inverse, six already checked modules retained identical sources, objects and direct dependency artifacts. The combined audit checks their declarations in the updated environment. A reused binary is linked to its source through the recorded hash. Binary identity across platforms is not required for a clean rebuild. Empty elaboration transcripts indicate successful silent Lean invocations. The corresponding exit codes and the separate kernel transcripts are recorded in the manifest.

The declaration audits include [the quotient basis](Evidence/Basis.lean), [the joint-closure lemmas](Evidence/Links.lean), [the finite tests](Evidence/RealTests.lean), [joint density](Evidence/Joint.lean), [Laurent coefficients and Taylor limits](Evidence/LaurentTaylor.lean), [B data and recovery](Evidence/BData.lean) and [the coefficient estimates and coverage](Evidence/Affine.lean). They cover 10144 declarations across 353 modules, with 8022 theorem constants including generated declarations. A separate import-only module is audited to have zero declarations. Each dependency list is compared with the matching printed axiom report. Permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The supporting audits cover [the coefficient modules](Evidence/TauCoefficient.lean), [the primitive-class argument](Evidence/Primitive.lean), [the ordinary B count](Evidence/Generic.lean) and [the fixed-target criterion](Evidence/Gap.lean).

The filling proof also has independent audit transcripts for [the physical maps](Evidence/Physical.lean), [the geometric lemmas](Evidence/Geometry.lean), [the actual strata](Evidence/Strata.lean) and [the final implications](Evidence/Conclusion.lean).

## Additional independent replays

The five packages AScalar, PairBReal, PairCReal, BCScalar and BCWire have 71 source files. Their earlier strict build stamps and primary and companion object hashes were checked against the recovered inputs. Their new independent replay logs, including all nine BCWire modules, are recorded separately from the new elaborations. [OriginalGame](Lean/Ch4/OriginalGame.lean) identifies the original scalar game on the sphere with the exact-degree error and the coverage condition for the actual limiting planes. Its nearest-point theorem describes every minimizer as the orthogonal projection onto a maximizing plane. It allows multiple maximizing planes and multiple nearest readouts.

For 4 physical modules the previous index recorded the source and object fingerprints but the paired transcripts were unavailable. This packet includes separate strict elaboration and kernel records for each of them. The supplementary section of the manifest records the earlier object references. It identifies the declaration scans that cover these modules in addition to the scans listed above.

## Historical and third-party inputs

The [earlier package reports](Evidence/Previous) supply replay inventories for 157 imported modules across nine packages. The verifier checks the original report bytes, the Lean and Mathlib pins, the trust setting, the permitted axioms and every selected source digest. The original reports also cover files outside this chapter. The manifest identifies only the files used here.

The packet includes 674 modules from [Tau Ceti](Lean/TauCeti/NOTICE.md). The license, upstream source identities and compatibility changes are checked by the reproduction script. For 679 restored modules the [prior records](Evidence/historical.json) include both saved transcripts and matching SHA-256 records for source, object, elaboration and replay. These checks preserve the original four-line records or the paired elaboration and replay receipts. The remaining reused entries are indexed by source and object, with separate links for the repository dependencies. A clean rebuild needs no binary artifacts from this packet.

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

The rebuild verifies the declaration-free import file during the audit. Modules are replayed by their full names. The checker also selects a module’s descendants when its name is a prefix. This avoids submitting entire large libraries to one checker process.

The restoration of `TauCeti.RingTheory.Localization.IntegerMultiple` used a 65536 KiB native Lean worker stack. The reproduction script applies the same resource option only to these inputs. The proof checking options are unchanged.

If you have the first-edition TeX source, add `--chapter-source path/to/chapter-04.tex` to verify the exact chapter used for the line references. The check normalizes line endings.

## Independent kernel checks

The method ledger in [the manifest](Evidence/manifest.json) distinguishes calls to the official command-line checker from calls to its import-based replay function. For 52 checks the [exact-name driver](Evidence/ExactReplay.lean) ran in a separate Lean process. It resolves the module, compares its actual object path with the requested object and calls the pinned LeanChecker module’s replayFromImports function. The official function reads the primary and private module data, reconstructs the imported environment with trust level zero and replays the new constants. The driver confirms each target only after its replay returns. Two recorded comparisons with the standard command line have identical output.

The main filling conclusions use the standard leanchecker executable. The optional cold rebuild uses that executable for every independent replay. The ledger records the SHA-256 hashes of the original Windows checker module, its source and the exact-name driver. These identify the recorded run without requiring another operating system to produce identical binary files.

For small sets of two to four targets, the [sequential driver](Evidence/ExactReplayGroup.lean) checks each resolved path and calls the same official function once per object. It uses the module’s own import environment each time. The verifier requires a successful exit for the whole sequence and all exact output lines in the declared order. It keeps the complete transcript under a common digest.

For the ordered groups in the ledger, the [dependency-ordered driver](Evidence/PrivateReplay.lean) checks the resolved object path, uses the final private part for a module-system source, and rejects missing companion files and invalid declaration tables. The starting kernel environment contains only external imports at trust level zero. It rejects any occurrence of a target among those imports, including indirect occurrences. The driver then calls Lean.Kernel.Environment.replay once for each target in dependency order. A nonzero return status invalidates the whole group. The verifier checks the recorded dependency order, external import closure and full ordered replay transcript.

## The physical geometry proofs

The 487 original physical source files are organized into 85 checked modules. Files using the module system stay separate from legacy imports. Each input has a local section. In Ch4Geom.M007 the proof of bProjectorCenter_continuousAt first proves continuity for an arbitrary continuous basis, then applies it to the specified basis. In Ch4Geom.M010 the proof of bNorm_common_poly abstracts the last two entries before comparing the six common entries. In Ch4Geom.M013 the proof compares coordinates 0 through 8 to establish equality of the six prefix polynomials and uses that equality in the sixth identity. Ch4Geom.M019 applies the same continuous-basis argument as M007 to the common A and C center. The seven edits in Ch4Geom.M030 and Ch4Geom.M032 use coordinate agreement on the common prefix, factorization identities for the final products, and a subspace argument for an abstract frame. Ch4Geom.M034 and Ch4Geom.M037 apply the same argument to the positive points of the two boundary paths. Ch4Geom.M028 passes through the continuous map to the centered slice and reads the vanishing coordinate for each normalized point. Ch4Geom.M048 uses the common normalized prefix to rewrite its two polynomials, then proves the identity with their coefficients as variables. The difference identity reuses the first seven normalized entries before applying polynomial subtraction. Ch4Geom.M051 proves membership of the lower polynomial in the common prefix by closure under addition and scalar multiplication. The translation of the quartic correction uses the common prefix and a polynomial identity with arbitrary coefficients. The terminal representation uses the normalized final product identity and polynomial equations with abstract coefficients. In Ch4Geom.M065, the shifted frame is the image of the eight actual vectors under translation. The proof checks the degree bound and leading coefficient of each vector before evaluating the translated determinant. Ch4Geom.M055 uses the current name for continuity of the subtype inclusion in the open chart proof. All twenty-two edited proofs retain their theorem statements. The verifier checks the edited proofs and reconstructs the original bytes. Its starting and ending byte offsets, original import header and source digest are recorded in the [assembly ledger](Evidence/geometry.json). The [verifier](verify_geometry.py) reconstructs each file, checks the imports and their order, and verifies the wrapper text and every source digest. The assembled polynomial-fiber module also exposes the original theorem name as a direct application of the archived proof carrying the suffix _legacyResidual. The verifier checks this wrapper word for word. The two final consumers have one import updated to the corresponding checked unit. No historical object is substituted for a newly assembled module.

To recover the archived source inputs, run `python -B verify_geometry.py --recover path/to/new-directory` from this directory. The target must be new. The archived files preserve the original import names. Reproduction of the checked theorem uses the assembled graph including the basis specialization and the compatibility declaration.

All assembled units have their own strict elaboration and independent replay records. Every declaration belongs to one of the 18 assembly audits. The [statement guide](STATEMENTS.md) points directly to declarations in the checked files.
