> **Historical crosswalk for the Lean 4.24 release.** Its replay command, hashes, and claims about unchanged source are for that release only, not for this Lean 4.37 port. For current commands, version relationships, and checked scope, use [README.md](README.md), `lean-toolchain`, `lake-manifest.json` and `comparator.clipped.json`.

# clipped-projections — Lean reproduction

All nine numbered results; open questions not covered.

Install elan (Lean/Lake), Git, Bash, sha256sum, and Python 3. Run bash replay.sh from this directory. The exact Lean files are unchanged from the independently checked source. The replay checks file hashes, rebuilds in a fresh output directory using --trust=0, and checks the recorded axiom sets. Lean 4.24.0, Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7. The AI-assisted verification is not human peer review.

## Statements and attribution

# Clipped projections in bottleneck ReLU reconstruction

[Minrui Xu, v1 preprint](https://doi.org/10.5281/zenodo.25040600). **Author build:** one import, [MAISClippedPaper.lean](MAISClippedPaper.lean), checks all nine numbered results. Theorem 3 has separate width-one and wider statements. [Exact declarations](targets.txt) list only `propext`, `Classical.choice`, and `Quot.sound` for each of the ten entries. This is a machine-checked author build; non-author review and independent builds have their own receipts.

## Manuscript → Lean

All names below are under `MAIS.AlignmentFrontier`. Here `s` is the manuscript’s S, `q=1-s`, `v=variance s`. The input law is the independent product of the original sparse-uniform mixture. Both reconstruction losses are expectations of the **sum** of squared coordinate errors, not its mean.

| Result | Lean declaration | Scope |
|---|---|---|
| §1 Lemma 1 | [Tied.Projection.lemma1](MAISProjection.lean) | Every real symmetric idempotent 2×2 matrix of rank one. Affine loss v; exact nonnegative savings as the integral of the negative-preactivation sum. No slope restriction. |
| §2 Theorem 2 | [Tied.Paper.theorem2](MAISClippedPaper.lean) | Reuses the existing [population-frontier proof](MAISAlignmentFrontier.lean): baseline, threshold zero, strict improvement at each positive budget, and the explicit tilt bound. `frontier_eq_index_inf` ties feasibility to the minimum row alignment. |
| §2 Theorem 3 | [Jump.theorem3_one](MAISRightLimit.lean), [Jump.theorem3_many](MAISMultiJump.lean) | Actual right limits and stated upper bounds, strict jump for k=1 at S>3/7 and for all 2≤k<m. |
| §2 Proposition 4 | [FullRank.proposition4](MAISFullRank.lean) | m=3, k=2, every interior S. Two unrestricted 17-dimensional non-strict local minima, all four matrices of rank two, loss q/3, alignment 1 vs 1/2, distinct predictors with expected squared separation 2q/3. |
| §3 Theorem 5 | [Tied.theorem5](MAISTiedBound.lean) | Sparse tied linear bottleneck, every m≥2n≥2. Both explicit upper estimates and strict improvement over both calibrations. |
| §3 Proposition 6 | [Tied.proposition6](MAISAxisReduction.lean) | Exact minimum over all block sizes summing to m, including empty blocks and zero columns; no unproved assumption that single-block infima are attained. |
| §4 Lemma 7 | [Tied.Pair.lemma7](MAISBalancedMinimum.lean) | Unique K-root in (0,1), positive optimal scale, exact balanced pair minimum B₂, and characterization including the two independent biases. The derivative and moment calculations are proved, not imported as certificates. |
| §4 Theorem 8 | [Tied.Pair.theorem8](MAISHighSparsity.lean) | For each n≥1, eventually Q₂ₙ,n = nF₂ = nB₂, attainment, the stack description for every minimizer, and the scaled limit n/3. |
| §5 Proposition 9 | [Tied.Recovery.proposition9](MAISRecoveryComparison.lean) | Full scalar criterion, Qrec < Prec = (m−1)v for all stated parameters including α=√2, and agreement for c=1 or d=1. [Optimal dictionaries exist](MAISScalarCriterion.lean); matching uses injectivity and signed normalized inner products for every optimum. |

## Shorter proof choices

* Lemma 1 uses the diagonal tilted loss to extract the mixed moment. The arbitrary projector follows from symmetry, idempotence and rank, including both coordinate axes.
* Lemma 7 proves strict decrease of K(a)/a on the open interval instead of subdividing parameters into root-count regimes. [Moment formulas](MAISBalancedMoments.lean) include all offsets; [the exterior comparison](MAISBalancedGain.lean) rules out missing maximizers.
* Theorem 8 bounds the whole relevant sublevel set via singleton events. Packing and a quantitative midpoint estimate force balanced pairs. An explicit stack attains the lower bound without invoking compactness of all weights.
* Proposition 9 optimizes over finite sign sets after proving the [inner coding formula](MAISScalarCode.lean). At α=√2, take paired magnitudes √t and biases t(1−s); the risk along this perturbation is an exact quadratic, still strictly below v for some t>1/2.

## Reproduction

Lean 4.24.0 (797c613eb9b6d4ec95db23e3e00af9ac6657f24b), Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7. With the pinned Lean toolchain, Lake and sha256sum installed, run `bash replay.sh` in a clean checkout. The script checks [all source hashes in import order](sources.sha256), fetches only the required Mathlib cache closure, then compiles into a fresh directory using `lean -j2 --trust=0`. For an ordinary Lake build, `lake build` targets the single entry. The saved author log used the same pinned dependency checkout and direct Lean commands, not a network installation test.

[Original reproduction release](https://github.com/nuodeng33/open-math-lean-studies/tree/5ae7ec82207dc7e68d086d2a504a06905e61258a/NeuralNetworkResearch/release/clipped-projections), ZIP SHA-256 `6c4a86b4d58970884385a78ad7dbe1f96f818df58bf923079c4e0cd3db7bdb96`. MAISClipping and MAISTiltedPair are unchanged. In MAISAlignmentFrontier, nine prior private declarations were exported for reuse. Theorem 2 is not claimed as a new proof.

## Boundary of this result

These are the manuscript’s numbered assertions, not new answers to §6’s open questions. No claim of exact right-limit values, a width-one jump for S≤3/7, full positive-mass output activation, a general closed-form tied optimum, an effective high-sparsity threshold or higher-dimensional recovery is made.
