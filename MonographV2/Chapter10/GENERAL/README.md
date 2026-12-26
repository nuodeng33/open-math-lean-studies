# MF01 GENERAL — source-only formalization of the original component theorem

Pinned manuscript: original GENERAL.md at commit eccec03246546d55c8436fe3e242baeed9691443. The original mathematical work and manuscript are credited to their author; this archive contains the formalization and exact replay material. It is not a claim that this archive was independently authored.

## Scope and exact theorem roots

* `GeneralRawFinal.lean`: `MF01.General.GENERAL_raw_component` proves the original all-budget component statement on the entire padded raw coefficient source, for every connected component containing a point of the actual robust, maximal, or local-relative-openness locus. One raw weight approximates the whole gap error profile uniformly, and the infimum equals the original unrestricted `SignBudget.E` at every gap. No additional geometric hypotheses remain. `GENERAL_raw_component_robust` explicitly places the same fixed good set inside the actual robust locus even when the ambient component is maximal or local-open. `GENERAL_raw_component_closed_outputs` classifies the actual closed component outputs for every positive budget.
* `GeneralSectionEight.lean`: exact §8 certificate/threshold, affordable precision family, indexed floor rule, identity-surjection obstruction, and strict budget-set preservation. These are consequences of the original component theorem, not assumptions.
* The proof uses actual normalized raw gate coordinates, centered formula (3), exact sign guards, finite codimension-two exclusions, and actual local sections. Both centered-to-raw and raw-to-centered maps are smooth globally in the finite ambient coordinate spaces and the actual raw→centered→raw roundtrip is verified. A separate stronger reverse homeomorphism/semialgebraic statement is not needed for the theorem roots and is not claimed as an additional packaged endpoint.
* The original manuscript is included in `provenance/GENERAL-original.md`. This archive contains no project object binaries, old versions, or author cache.

## Reproduce

1. Install Lean 4.37.1 (toolchain file), and use Mathlib pinned at commit 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf.
2. In an environment with network access to official dependencies, run `lake update` and optionally `lake exe cache get` to obtain the pinned Mathlib dependency artifacts. The pinned Mathlib upstream manifest is supplied for provenance. Alternatively use an existing verified pinned Mathlib environment and pass `--lean-path` to replay.py. No project .olean files should be supplied.
3. Run `lake env python3 replay.py`. The script checks every exact source SHA, compiles all project modules into a fresh separate directory using Lean `--trust=0 -DwarningAsError=true`, checks the printed final theorem axioms, and runs leanchecker on all final roots. It saves all compiler logs, independent replay exit receipts, exact theorem statements and new project object SHA in the reported directory.
4. The official Lean and Mathlib libraries are pinned prerequisites. A project-source clean replay is not a claim that the entire upstream Lean/Mathlib library was itself cold-rebuilt. The author-environment object hashes in source-manifest.json document the verified actual source/object selection, not a requirement that new object bytes be identical across different absolute paths.

No sorry, admit, custom mathematical axioms, or direct external program-result axioms are included in the claimed theorem roots. Final allowed foundation is Lean's standard propext/Classical.choice/Quot.sound only.

