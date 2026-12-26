# Structural Competition in Computation · Lean 4.37.1

This directory contains incremental proof checkpoints for the [first edition](https://doi.org/10.5281/zenodo.25578336). The second edition remains in preparation. These checkpoints share the pinned sources in [Monograph](../Monograph) and [StructureCompetition/Lean](../StructureCompetition/Lean).

## Evidence by chapter

| Chapter | Scope |
| --- | --- |
| [1 · Normalization and elimination](EditionOne/Chapter01/sources.json) | Three final modules on products, echelon degrees and finite rational families |
| [2 · Stationary points](EditionOne/Chapter02/sources.json) | Original signed rational samples, the affine count and audit entries |
| [3 · Original finite equations](TransferIndex/README.md) | Coefficient-by-coefficient comparison for 265 historical systems and 61 uses in the ninth- and tenth-coefficient arguments |
| [3 · Finite fields](Finite/README.md) | Systems 000, 010, 151, 220, 235 and 272 over the field of 31 elements, each using its original generators |
| [3 · Quadratic displacement](Shift/README.md) | The two implications from the eleven normalized residue equations in Section 3.7 |
| [3 · Ordered samples](Chapter03/Lean/OrderedSample.lean) | Original remainders, signed errors and Jacobian residues, with the parity implication kept conditional |
| [3 · Constant chart 24](Chapter03/Lean/SecondFiniteConstantNeitherSplit.lean) | Two branches for the printed pair of residual equations in the second reflection |
| [3 · Sixth residual packet](Chapter03/Lean/SixthPacketExhaustion.lean) | Length at most four under the local hypotheses, lifting to a complete ring and exhaustion when four distinct branches have been supplied |
| [3 · Ordered pencils](Chapter03/README.md) | Three Jacobian residues, even geometric degree of the mixed map H, coordinate recovery and the second reflection, including the corrected sign in the row combination of Section 3.7 |
| [4 · Joint density](Chapter04/STATEMENTS.md) | Real chart closures and worst errors, quotient bases, B and C degeneracies, Euclidean bounds, Taylor limits, the projective double cover, all six levels of the Taylor flags and the generic parity criterion |
| [5 · Theorem index](Chapter05/Published/README.md) | Links to 45 named statements in the first edition, with the corresponding historical audits |
| [5 · Joint rank](Chapter05/JointRank/README.md) | Transfer from the schedule certificate to the full derivative rank of the corresponding circuit |
| [5 · Unrestricted real boundary](Chapter05/Rolling/README.md) | The second term, its reciprocal remainder and sequential preparation, with the original verification records |
| [5 · Algebraic upper bounds](Chapter05/PrefixEight/README.md) | The unrestricted bounds D(8) ≤ 56 and D(9) ≤ 72 from actual prefix histories |
| [5 · Block evaluation and cuts](Chapter05/RawCut/README.md) | Integer rounding in §5.1 and the cut inequality for the original gate weights in §5.4 |
| [5 · Prefix dimensions](Chapter05/PrefixLower/README.md) | Eleven necessary dimensions for an open image, the fourth cut, and the upper bounds 44, 56, 72 and 88 at budgets 7 through 10 |
| [5 · Printed source determinants](Chapter05/PrintedShort/README.md) | Eight exact residues for the seed 1234 recurrence in the first edition |
| [5–6 · Prefix ranks and quartic geometry](Chapter05/PrefixBase/README.md) | Rank and reconstruction lemmas, horizontal cylinders, tilted closures and the projection test for a chamber |
| [6 · Eight-product histories](Chapter06/Eight/sources.json) | The actual finite sieve, generic flag finiteness, all 32 open images and 31 archived inverse checks |
| [6 · Canonical coordinates](Chapter06/History/manifest.json) | All 32 words, the split into nine deeper drops and 23 other words, and a lift with zero constant slots for every multiplication |
| [6 · Real open images](Chapter06/README.md) | All 21 horizontal and 11 tilted programs, with 57×57 derivatives and nine exact degrees per program |
| [6 · Typical costs](Lean/Ch6Upper/TypicalCostActual.lean) | Proposition 6.2 and the exact endpoints in Proposition 6.7 |
| [6 · Seven-product sieve](Lean/Ch6Upper/SevenFlagPublished.lean) | Rational exclusions at 43 and above 44, and one exceptional polynomial for all discarded paths at 44 |
| [6 · Row estimates and density](Lean/Ch6Upper/PublishedRowBounds.lean) | Strict matrix bounds on six closed boxes and the guarded chart criterion at degree 44 |
| [6 · Degree tables](Lean/Ch6Upper/PublishedSpectra.lean) | Exact constructions, open images and the density costs at degrees 29, 30 and 31 |
| [6 · Local convexity](Lean/Ch6Upper/LocalClassification.lean) | Reduction to one finite window and its [unconditional discharge](Lean/ActualClassification.lean) |
| [6 · Volume at degree 32](Lean/SixFreeProbability.lean) | Probability of the explicit sufficient region in the 31-coordinate cube, with the circuit inclusion still to prove |
| [6 · Volume at degree 44](Lean/SevenVolumeTotalSplit.lean) | The full grid of integer loss terms and their weighted rational sum |
| [6 · Weighted boxes](Lean/WeightedBoxes.lean) | Exact invariance of the proportion of computable centered monic polynomials under positive weighted dilation |
| [6 · Simultaneous constraints](Lean/JointBoxResidual.lean) | Rectangular fixed points, a simultaneous residual equation and the normalized six-product consumer |
| [6 · Two planar tests](Lean/JetWords/Angles.lean) | Sharp angular radii and the [closed-component criterion](Lean/JetWords/Touch.lean) for a projected open interval |
| [7 · Presentations](EditionOne/Chapter07/sources.json) | Connected images, coverings, the cubic example and artificial components |
| [8 · Matrix strategies](EditionOne/Chapter08/sources.json) | The corrected entry point with all 293 source identities and 15 final audit reports |
| [9 · Binary forms, tensors and angular competition](EditionOne/Chapter09/sources.json) | All 566 source hashes, 15 binary probes and 16 reported endpoints including attainment for every nonempty menu |
| [10 · Sign approximation](Chapter10/README.md) | The component theorems for four products and arbitrary budgets, with separate source trees and original independent receipts |

The [archive guide](EditionOne/README.md) distinguishes original kernel receipts from new runs and lists the source graphs for Chapters 1, 2, 7, 8 and 9.

From the repository root, run `python -B MonographV2/check_all.py --test` to check the saved evidence and the rejection tests. Each chapter describes its separate clean-build command. Module and declaration counts measure the checked implementation. They do not measure the proportion of the book proved.

## Chapter 6 · Typical costs

The packet follows the target space in the book. A vector belongs to this space exactly when its leading coordinate is nonzero. The cost uses actual real programs, and a gap is the complement of the closure of the entire budget image in that space.

| Result | Lean declaration | Scope |
| --- | --- | --- |
| Proposition 6.2 | [published_typical_endpoints](Lean/Ch6Upper/TypicalCostActual.lean) | Finiteness and nonemptiness of typical costs, first open image, first gap-free budget, and the rational identity criterion |
| Proposition 6.2 | [published_degree_max](Lean/Ch6Upper/TypicalCostActual.lean) | Greatest degree at which the largest typical cost fits the budget |
| Proposition 6.7, general step | [extra_product_of_boundary](Lean/Ch6Upper/TypicalExtra.lean) | Assumes the preceding algebraic boundary lies below the degree, a nonempty open image at the given budget and universal coverage at the next budget |
| Proposition 6.7, stratum | [full_cost_stratum](Lean/Ch6Upper/TypicalExtra.lean) | Under next-budget coverage the open gap equals the interior of the next cost stratum |

The three applications at degrees 32, 44 and 56 require their own construction and boundary proofs. The indicator of an open gap stays symbolic. No exact value for the gap-free degree at budget 6, 7 or 8 follows from this checkpoint.

### Evidence for typical costs

The [manifest](Evidence/Typical/manifest.json) covers 113 project sources. The seven modules in this packet have strict elaboration and independent kernel evidence. Four archived replays match both the source and the locally rebuilt main object byte for byte. The other three have local replays. [Inspect.lean](Evidence/Typical/Inspect.lean) checks the axioms of all 199 declarations, including private ones. The 138 theorem constants include generated declarations. Six selected statements also have explicit axiom reports.

The recorded object hashes connect each historical replay to its source and build. Rebuilding does not require a matching binary hash across platforms. The two checks below verify the saved evidence and run negative tests from the repository root.

```sh
python -B MonographV2/replay.py
python -B MonographV2/test_replay.py
```

For a new build, use the toolchain and Lake lock in `StructureCompetition/Lean`. Once the dependencies and their Mathlib cache are available, run the following command. Use `--packages` to select another checkout of the same locked dependencies.

```sh
python -B MonographV2/replay.py --build
```

The build uses a temporary directory, the pinned sources, strict elaboration with trust level zero, a declaration audit, and `leanchecker -v` on each of the project namespaces. Generated objects are excluded from Git.

## Chapter 6 · Weighted boxes and fixed points

The proof of [coverageFraction_dilate](Lean/WeightedCoverage.lean) applies the transformation to the whole program image in both directions. The volume argument uses an injective measurable map with measurable inverse. It works for an arbitrary subset of the centered coefficient space. The identity [centeredRowsBox_fraction](Lean/WeightedBoxes.lean) specializes the comparison to the bounds `|x i| ≤ L^(r-i)` for every positive scale.

[BoxFixedPoint](Lean/BoxFixedPoint.lean) conjugates a continuous map of a rectangular box to the unit cube. [JointBoxResidual](Lean/JointBoxResidual.lean) combines a zero of the residual with an equality for the auxiliary coordinates. [SixNormalizedJoint](Lean/SixNormalizedJoint.lean) checks the normalized six-product interface. [SevenRectangles](Lean/SevenRectangles.lean) proves the covering of the ten central windows and the clipped scale identity. The application still requires the numerical row and guard certificates and the measure of the successful unit-cube targets.

The `Scales` packet covers three modules and the `Joint` packet covers four. Both have local strict elaboration, kernel replay and declaration audits. The three dependencies from [harfe's fixed-point project](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c) keep their [MIT license](Lean/FixedPointTheorems/LICENSE). The original sources of the two Sperner lemmas are unchanged. The application file uses the Lean 4.37.1 names `Finset.ne_empty_iff_nonempty.mp` and `continuous_subtypeVal`. The three source and main object digests agree with the original handoff. A fresh build also replays this dependency namespace.

```sh
python -B MonographV2/replay.py Scales --build
python -B MonographV2/replay.py Joint --build
```

## Chapter 6 · Seven-product sieve

[Proposition 6.5](Lean/Ch6Upper/SevenFlagPublished.lean) starts from the unnormalized program register. Each productive gate records its two input degrees in decreasing order and the new leading degree. Away from the zero locus of a single nonzero rational polynomial, every such history at degree 44 has the following triples.

```text
(1,1,2) (2,2,4) (4,4,8) (8,4,12) (12,12,24) (12,12,20) (24,20,44)
```

[Normalization](Lean/Ch6Upper/SevenFlagRawHistory.lean) preserves the recorded degrees. [Accounting](Lean/Ch6Upper/SevenFlagSamePath.lean) bounds the parameters of the given trajectory. The [enumeration](Lean/Ch6Upper/SevenFlagTraceFamily.lean) includes discarded branches, and [specialization](Lean/Ch6Upper/SevenFlagTraceSpecialize.lean) preserves a prescribed sequence. The [finite product](Lean/Ch6Upper/SevenFlagEveryPath.lean) combines the rational obstructions. The accompanying [45-coordinate map](Lean/Ch6Upper/SevenFlagOriginalGeneric.lean) has finite fibers and local uniform bounds on coordinates and reciprocal guards on a generic locus. The algebraic boundary is 44. The exact gap-free degree at seven products remains open.

The [manifest](Evidence/Sieve/manifest.json) pins 340 project sources. The declaration audit covers 1,444 declarations in 93 chapter modules, including generated and private constants. Three additional files only re-export existing library modules. Of the 96 records, 47 have local kernel replays and 31 have prior strict and replay logs with matching sources and objects. For the remaining 18, the archive supplies the four original SHA-256 digests. Both the source and main object have been matched, and the local strict log is included. Those 18 historical replay logs are available by digest only. The six new modules leading to `published_seven_sieve` have local kernel logs.

Run `python -B MonographV2/replay.py Sieve` to verify the archived evidence. Add `--build` to rebuild and replay the full dependency closure locally.

## Chapter 6 · Degree tables and local convexity

The [open image table](Lean/Ch6Upper/PublishedSpectra.lean) gives all degrees with nonempty interior. For six products these are the degrees through 28 together with 30 and 32. For seven products they are the degrees through 42 and degree 44. The least budgets for density at degrees 29, 30 and 31 are 7, 6 and 7.

The [monomial neighborhood](Lean/Ch6Upper/MonicNeighborhood.lean) and [fixed inverse](Lean/Ch6Upper/DifferentiableBox.lean) lemmas use arbitrary coefficient neighborhoods and differentiability on a closed box, respectively. The fixed inverse gives a unique preimage in the box and an invertible derivative there. The [typical cost result](Lean/Ch6Upper/TypicalCostSummary.lean) applies to the actual images at degrees 32, 44 and 56. It leaves the three indicators of a gap unevaluated.

The [first step](Lean/Ch6Upper/LocalClassification.lean) verifies four of the five inputs in the [first edition bridge](../Monograph/Legacy4371/Connections/LocalConvexityBridge.lean). The remaining condition is exactly the exclusion of degrees 57–61 at budget eight, equivalently d(8) ≤ 56. The [prefix obstruction](Chapter05/PrefixEight/src/PrefixEightBound.lean) proves D(8) ≤ 56 without a cap on intermediate degrees. The [completed classification](Lean/ActualClassification.lean) combines this with d(8) ≤ D(8) and the open-image witness in degree 56.

The larger algebraic degrees D(5), D(6), D(7), D(8) are 20, 32, 44, 56. The respective real density degrees d(6), d(7), d(8) remain in {30, 32}, {42, 44}, {55, 56}. Both convexity tests hold exactly when their triple is (32, 44, 56), (30, 42, 56) or (30, 42, 55). Neither test is assumed to hold. No triple is selected.

The [cross-chapter check](Evidence/Classification/manifest.json) covers 405 sources, matching all 222 common sources between the two packages. It includes the main object identities for the final module before and after kernel replay, 18 theorem declarations and 11 explicit reports. Run `python -B MonographV2/replay.py Classification --build` to rebuild all imports and the final theorem.

The [Upper manifest](Evidence/Upper/manifest.json) pins 411 sources, including the shared dependencies of the preceding packets. The audit covers 7,489 declarations in 130 chapter modules, including 5,312 theorem constants. There are three more import bridges. The 133 module records include 59 local replays and 56 prior pairs of logs matched by source and object. The same 18 historical entries as in the sieve retain the four digests and a local elaboration log. Counts include shared modules and should not be added across packets. Run `python -B MonographV2/replay.py Upper --build` for an independent build.

## Chapter 6 · The printed row bounds

The [uniform row criterion](Lean/Ch6Upper/PublishedRowBounds.lean) gives three constants strictly below the thresholds in the last three columns. They bound the inverse matrix in row norm, the preconditioned residual at the center and the derivative defect throughout the **closed** parameter box.

| Chart | Box radius | Inverse | Residual | Defect |
| --- | ---: | ---: | ---: | ---: |
| [Degree 42](Lean/Ch6Upper/OriginalBounds42.lean) | $2^{-60}$ | $277$ | $2^{-121}$ | $2^{-32}$ |
| [Degree 55](Lean/Ch6Upper/OriginalBounds55.lean) | $2^{-40}$ | $2^{18}$ | $2^{-160}$ | $1/4$ |
| [Alternative degree 55](Lean/Ch6Upper/OriginalBoundsH.lean) | $2^{-26}$ | $12500$ | $2^{-49}$ | $3/5$ |
| [Cubic line, six products](Lean/Ch6Upper/OriginalBoundsC6.lean) | $2^{-23}$ | $128$ | $2^{-150}$ | $1/4$ |
| [Cubic line, seven products](Lean/Ch6Upper/OriginalBoundsC7.lean) | $2^{-28}$ | $1024$ | $2^{-150}$ | $1/4$ |
| [Cubic line, eight products](Lean/Ch6Upper/OriginalBoundsC8.lean) | $2^{-32}$ | $512$ | $2^{-150}$ | $1/4$ |

The last two certificates use [43](Lean/Ch6Upper/ForwardC7.lean) and [55](Lean/Ch6Upper/ForwardC8.lean) individually checked forward columns. These bounds use the ordinary row norm. The [degree-44 reduction](Lean/Ch6Upper/ChartDensity44.lean) characterizes density on the locus of nonzero leading coefficient by the actual guarded chart. Outside an algebraic exception, one neighborhood and bound work for every preimage, the two reciprocal guards and a finite family of prescribed rational functions. The density question remains open.

Run `python -B MonographV2/replay.py RowBounds` to check the saved evidence. The [ten new modules](Evidence/RowBounds/manifest.json) reuse the exact sources from Upper and Sieve. Their 111 linked project objects must have identical digests. The independent checks run the official [replay function](Chapter03/Evidence/ExactReplay.lean) after comparing the resolved object path with the expected one. The [audit](Evidence/RowBounds/Inspect.log) lists 1,198 declarations, 1,068 theorem entries and 13 selected endpoints. Pass `--build` for a fresh replay.

## Chapter 6 · The six-product volume integral

[SixMomentAssembly](Lean/SixMomentAssembly.lean) integrates the distribution of the maximum over the 24 retained coordinates. It bounds the probability of the exceptional event by a number strictly below 25,961 / 1,000,000,000. [SixFreeProbability](Lean/SixFreeProbability.lean) accounts for the null hyperplane and restores the four free coefficients. The exact region `sixOriginalGood` occupies more than 99.997403% of the unit cube for coefficients of degrees 0 through 30. Converting that measure into coverage by programs still requires `sixOriginalGood ∩ sixOriginalCube ⊆ sixOriginalCovered`. This hypothesis is explicit in `sixOriginalCovered_volume_of_chart`.

The [evidence](Evidence/SixProbability/manifest.json) contains the strict elaboration and fresh kernel logs for all 16 modules, an audit of 263 declarations and 33 named reports. Run `python -B MonographV2/replay.py SixProbability --build` to rebuild the dependency closure.

## Chapter 6 · The seven-product loss grid

The [individual entries](Lean/VolumeGrid) evaluate the integer integration in Section 6.4 with 24 intervals in each of the first two coordinates, 288 in the third and denominator 2^36 for the rounded lower bounds. For each pair of indices the computation includes all 288 cells. The 24 slice totals give the [weighted loss](Lean/SevenVolumeTotalSplit.lean) of 3,946,762,319,226,112,845,519. After the prescribed normalization, the rational expression is strictly below 17,278 / 1,000,000. The geometric interpretation still needs the conditional measure estimates and all eleven chart certificates.

The [audit](Evidence/Grid/manifest.json) covers 1,312 declarations in 57 modules. Each pair of row and slice files has one independent kernel log naming both modules. Eight other modules have individual kernel logs. For `SevenVolumeWeightedAbstract`, the local source and main object match the archived four-digest receipt and the local elaboration log is included. The original kernel log is known by digest. Run `python -B MonographV2/replay.py Grid --build` for a fresh build.

## Chapter 6 · Two planar tests

[Angles](Lean/JetWords/Angles.lean) uses the real inner-product angle on the complex plane. It takes the infimum over unit directions of each cone, proves a bound at every unit vector and exhibits a vector attaining that bound. The cone of slopes between −1 and 1 has maximum angular distance π/4. Including the vertical line reduces it to π/8. These are the angular quantities in the example on page 141.

[Touch](Lean/JetWords/Touch.lean) proves the criterion on page 144 for any nonempty projected open interval. It is disjoint from every component of the complement of a closed set H exactly when one component of H contains the whole closed interval. The theorem also applies directly to a planar chamber with that projection. A two-point example verifies why testing endpoint membership separately can fail. No section of the inverse program map is assumed.

Run `python -B MonographV2/replay.py Planar` for the saved evidence, or add `--build` for a fresh elaboration and kernel replay.
