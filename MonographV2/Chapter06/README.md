# Chapter 6 · Real open images at degree 56

For every one of the 21 horizontal and 11 tilted labels, there is a nonempty ordinary open set in the space of 57 real coefficients. Every point of that set is produced by an eight-product program with the prescribed degrees. The two quantified results are [`horizontal_exact_history_open` and `tilted_exact_history_open`](Open32/src/Sec5All32.lean).

Each label has its own open set. This result does not decide whether the union is dense, or whether the maximum degree for density with eight products is 56. The finite sieve and the open sets together identify exactly which histories have full dimension.

## Reading the proof

The [aggregate](Open32/src/Sec5All32.lean) retains the original eight pivot degrees and the output degree for each program. For example, [Path 23](Open32/src/EndPath23.lean) combines a [parameterized circuit](Open32/src/RankPath23.lean), [nine local degree conditions](Open32/src/GuardPath23.lean) and a [numerical certificate](Open32/src/CertPath23.lean). The [shared integer argument](../Chapter05/PrefixBase/src/PackedCert.lean) and [rank lemma](Open32/src/PackedRank.lean) convert the certificates to a statement about real rank. The [program lemma](Open32/src/EightGatePrograms.lean) supplies membership in a genuine output space.

## Verification

Run `python -B replay.py` and `python -B test_replay.py` here. The saved evidence comprises 147 reachable Lean sources, 137 producer elaboration receipts and 18 independently matched earlier sources, with some overlap. Ten imports are shared with [Chapter 5](../Chapter05/PrefixBase/src) and one with the [program model](../../StructureCompetition/Lean/StructureCompetition/PencilSelection/Program.lean). The independent review rebuilt and replayed PackedCert, PackedRank and Sec5All32. There are [32 individual axiom reports](Open32/Evidence/logs/AllEndpointAudit.log) and [five reports for the three rebuilt modules](Open32/Evidence/replay.log). The [producer](Open32/Evidence/SHA256SUMS) and [independent review](Open32/Evidence/AUDIT.SHA256SUMS) lists include some historical scripts outside this selection.

The [integer check](exact.py) walks the literal terms, computes polynomial coefficients by convolution and evaluates their gradients by reverse differentiation at the 57 integer sample points. It tests the three explicit matrices modulo 101. For the other 29 certificates it decodes the inverse and quotient, checks the digit bound and tests every entry of the integer identity `J R = I + 101 Q`. The independent arithmetic is a diagnostic. The Lean statements use the proved rank criterion and kernel reductions.

To compile the entire closure and run a separate kernel replay of each module, use `python -B replay.py --build Open32 --packages PATH`. The path must contain the pinned [Lake packages](../../StructureCompetition/Lean/lake-manifest.json) with Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Use Lean 4.37.1. The rebuild includes the additional endpoint probe file and works in an empty temporary directory.

## The finite sieve and the reverse maps

The [history archive](Eight/sources.json) resolves 587 modules, including all 147 in Open32. Of these, 306 come from the shared library, one of which is also in Open32. The 135 additional source files under [Eight/src](Eight/src) supply the rest.

* [FinalSieve](Eight/src/FinalSieve.lean) proves that a genuine eight-product program with algebraically independent degree-56 output coordinates has a history on a specified finite list. The [384-source calculation](Eight/Evidence/Roster/order.txt) has 51 saved log and object records. The ten extra row references point to the single batch SieveRow021.
* [GeneralFlags56](Eight/src/GeneralFlags56.lean) proves generic finiteness of the flags for the 32 surviving words. These flags are sequences of register subspaces. [OriginalDensity](Eight/src/OriginalDensity.lean) and [UnlistedWord](Eight/src/UnlistedWord.lean) state the density equivalence and the exceptional set result with the table certificate explicit. The [independent record](Eight/Evidence/General/replay.log) covers 49 reports and 24 sets of source, object and log digests.
* [AllStrictWords](Eight/src/AllStrictWords.lean) identifies the words for the open images. The [nine constrained inversions](Eight/src/ReverseAllNine.lean) and [22 more saved inverse checks](Eight/Evidence/Reverse) cover 31 distinct labels. The inherited inverse records do not include Path25. This archive alone does not supply an exhaustive canonical inverse theorem.

Use `python -B replay.py --build Eight --packages PATH` for a fresh build and replay of this graph. The default check verifies the archives and repeats the exact finite arithmetic. It does not rerun Lean.

## From real histories to coordinates

[The finite profile](History/src/ShapeOf32.lean) checks the actual list by kernel reduction. Each of the 32 distinct words has eight gates, seven distinct ordered input pairs and pivots at most 56. For a repeated pair of leading degrees, replace one of the two degrees by its largest earlier lower pivot. The larger of the two resulting sums is the comparison degree. Exactly nine words have a new pivot strictly below this degree. The other 23 have no such drop.

[Removing constants](History/src/CanonicalZeroRows.lean) preserves the register subspace and its pivot representation. The [coordinate theorem](History/src/CanonicalFreeCoordinates.lean) then lifts any polynomial of the terminal subspace of a listed history. It produces free coefficients with zero constant slots on both sides of each multiplication, and a readout equal to the original polynomial. The separate readout still has its constant term. This step does not require an inverse formula for any individual chart.

The [manifest](History/manifest.json) records the original sources, the grouping into Lean modules, their imported objects and the objects used for independent kernel replay. The [audit](History/Evidence/Inspect.log) covers the full set of declarations in those modules. The default check reconstructs every grouped source in memory and verifies the saved records. For a fresh compilation and replay, use `python -B replay.py --build History --packages PATH`.

## Original charts and degree guards

For each of the 32 names the [two implications](History/src/CanonicalLiteral32.lean) identify the outputs of its original degree history with the image in canonical coordinates. The actual leading degree conditions still apply. The [density equivalence](History/src/CanonicalLiteral32.lean) therefore concerns the original real target set. The [exclusion argument](History/src/OriginalEndpoint.lean) controls the targets outside the 32 words. It makes no assertion that the union is dense.

The current [replay](History/manifest.json) groups proof sources into 64 modules and checks 515 files in their dependency graph. It records 32,983 declarations and 265 named reports. The original [chart file](History/src/DeclaredCharts.lean) is preserved. During reconstruction the [driver](histories.py) adds the missing import of `DoubleChartKernel` and rewrites a coefficient identity in the hypothesis so that the degree index in the target stays fixed. Both changes are checked against the original file digest.

## Which histories have full dimension

[The classification](History/src/Dominant32.lean) gives both directions. Among histories with at most eight products, exactly the 32 listed words have a nonempty interior in the 57-dimensional real coefficient space. The [union of all other images](History/src/OtherImages56.lean) lies in a polynomial zero set of measure zero.

[The coverage theorem](History/src/CanonicalBoundary.lean) identifies membership in the eight-product output set with membership in one of the named charts outside a polynomial zero set of measure zero. Both sides concern actual outputs. This equivalence leaves the density of the chart union open.

The assembled proof of `exact_price` uses the upper bound for each word and an algebraically independent point in its open image for the reverse bound. It proves that the sum of the scalar count and the number of pivots at most 56 is 57. The [assembly checker](histories.py) verifies this substitution against the archived source. All 99 grouped modules passed strict compilation and kernel replay. The audit records 39,913 declarations and 398 named reports.

## Third-party source

[ForwardDiffOriginal.lean](Open32/src/ForwardDiffOriginal.lean) is an unchanged copy of [Mathlib.Algebra.Group.ForwardDiff](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Group/ForwardDiff.lean) at the pinned revision. The original author notice is preserved. This file is distributed under the [Apache License 2.0](Mathlib-LICENSE).
