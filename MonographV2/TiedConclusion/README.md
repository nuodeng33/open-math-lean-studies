# The tied point in characteristic 31

[The Lean conclusion](FirstPoleTiedCertificate.lean) consumes the original
unit-ideal proof for [019](../Compact019Receipts/Lean/NW019T/Final.lean) and
the [five other unit ideals](../TiedBigJobs/Lean/TiedBig/All.lean). The first
step rewrites the archived list of generators using its proved equality.
The second applies the
[case analysis](../Chapter03Checks/Source/FirstPoleTiedFinalReduction.lean).
The statement has no ideal-membership parameters.

## Reproduction

The archived computations have 1,160 and 384 modules with eleven in
common. Both receipts must agree on every file in the intersection.
The reduction has 785 modules, 24 of which already belong to those two
computations. With the new conclusion, the union has 2,295 distinct modules.

The program checks the two receipt hashes and the recursive digest of the
[reduction at its input revision](https://github.com/nuodeng33/open-math-lean-studies/tree/1fa9c6c6c7639fe4263ace697b21180601fe7746/MonographV2/Chapter03Checks).
That digest binds all source hashes, direct imports, settings and compiler
products in the closure. The program checks the cached files against the
digests before linking them. All imports resolve under a single project
root. If an overlapping object differs, downstream modules using it are
rebuilt in topological order.

Run `python3 -B MonographV2/TiedConclusion/join.py` to check the input
receipts and import graph. For a full replay, pass the three verified build
directories and the pinned Lean and library directories as in the
[workflow](../../.github/workflows/tied-conclusion.yml). It checks the two
theorem signatures, audits the new declarations, and invokes Lean's stock
`leanchecker` on the conclusion. With `--all`, it also independently
replays the 761 further modules in the reduction. The program emits the
completion record only after checking every file again.

The scope here is the tied point. The other leading point and the
passage from place counts to the parity of the ordered degree require
their own proofs.
