# First-edition source graphs and archived checks

These files connect the proof packages to [the published text](https://doi.org/10.5281/zenodo.25578336). They preserve the distinction between a recorded build and a new kernel replay.

| Chapter | Sources reachable from these entries | Evidence in this directory |
| --- | ---: | --- |
| [1](Chapter01/sources.json) | 13 | Three final modules on [normalization of gates](Chapter01/src/NormalizedDegreeIdentity.lean), [preservation of span](Chapter01/src/NormalizedSpanEquality.lean) and [finite rational elimination](Chapter01/src/FiniteRationalElimination.lean), with paired elaboration and kernel records. The other ten sources belong to the existing base. |
| [2](Chapter02/sources.json) | 230 | The two [original rational samples](Chapter02/src/Ch2SignedEndToEnd.lean), the [affine count of 22](Chapter02/src/Ch2AffineStationaryCount.lean) and the audit modules. The sample record covers 225 modules, including 27 new signed-sample modules, and names three kernel roots. The 69-module affine check has its own receipt. Its graph overlaps the sample graph. |
| [7](Chapter07/sources.json) | 147 | A [change of presentation](Chapter07/src/SignCompetition/ArtificialCurvesFinal.lean), [connected output sets](Chapter07/src/StableConnectedOutputs.lean), [coverings](Chapter07/src/StablePresentationComplete.lean) and [the cubic jump](Chapter07/src/CubicJumpLiteral.lean). The packet has 141 recovered elaborations, five additional elaborations and eight explicit project kernel logs. The existing perturbation module completes their imports. See the [broader chapter audit](../../StructureCompetition/Lean/Audit/CHAPTER7_BLIND.zh.md). |
| [8](Chapter08/sources.json) | 293 | The [corrected entry](Chapter08/src/CorrectedChapterEight.lean) combines nine additions with 284 sources from the fixed upstream tree. The four independently rebuilt modules have their own object hashes and the final declaration report names 15 statements. The spacing theorem uses the stated sufficient hypotheses. The oscillating example excludes the historical converse, as described in §8.7. |

## Verification

From this directory, run `python -B replay.py` and `python -B test_replay.py`. The offline checks resolve every local import, validate the project source digests and examine the saved receipts. The original hash lists may also name historical launch scripts or reports. Only the proof sources and selected records enumerated by [FILES.sha256](FILES.sha256) are included here. No machine-specific launcher is needed.

For a fresh replay, add `--build 1`, `--build 2`, `--build 7` or `--build 8`. Use Lean 4.37.1 with Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Supply `--packages PATH` to point to the directories of the dependencies pinned in the [Lake manifest](../../StructureCompetition/Lean/lake-manifest.json). The script elaborates in an empty temporary tree and separately calls the official [import-based replay function](../Chapter03/Evidence/ExactReplay.lean) for each module. A wrong resolved object path fails the check. Compiler flags, exit status and declaration reports are checked at each step.

The counts refer to these specific entry points. Chapters may share sources. Earlier geometric results in Chapter 7 and consequences elsewhere in the monograph have their own receipts.
