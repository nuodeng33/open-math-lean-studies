# MF-01 SignCompetition FOUR: source-only end-to-end reproduction

The original statement is included as `Original-FOUR.md` (SHA256
4af38d530b4f5ec9bf2a192d50bda9911ff72ccb3067b764b558bf1d38c0eeec;
original source revision eccec03246546d55c8436fe3e242baeed9691443).
This archive contains exactly 59 Lean sources. It includes no generated
Lean objects, dependencies, or caches.

## Main theorems

- `MF01.FourBoundary.original_FOUR_full` in `src/FourFinal.lean`:
  the true raw four-product coefficient map, all three openness loci equal,
  1024 connected and path-connected components, exactly two distinct
  output closures, every component's original sign-error infimum at every
  gap, and one weight in each component uniformly approximating a whole
  error profile. Supporting theorem `actual_closed_union` identifies their
  union with the true raw output closure.
- `MF01.FourBoundary.power16_norm_distances` in
  `src/FourNormDistance.lean`: the two closures have different distances
  to the coefficient vector of x^16, for every real linear norm.

This is the original FOUR theorem, not an assertion about higher budgets,
attainment or continuous optimal choices. The actual gate compiler's
full real parameter space includes 34 active and 20 unused slots.

## Exact versions and reproduction

Use Lean **4.37.1**, commit
`6be762c4573d467cf3159beda61a8e74cc269a36`, and Mathlib commit
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The original Mathlib
`lake-manifest.json` is included as `mathlib-lake-manifest.json`.
Install the toolchain through elan; obtain the exact official Mathlib
checkout and its pinned package dependencies. From that checkout, use
`lake exe cache get` (official pinned Mathlib cache) or build the
dependencies from source. No local proof objects from this package are
reused. Verify the official dependency checkout's integrity before use.

From this extracted directory, run:

    bash replay.sh /absolute/path/to/mathlib4

The script checks the source archive SHA256 manifest, verifies the
Mathlib HEAD and exact dependency manifest, checks the Lean release,
creates a fresh output directory, recompiles the 59 listed modules with
`--trust=0 -DwarningAsError=true`, runs `leanchecker` for every module
and verifies both final declarations' axiom reports. Only
`propext`, `Classical.choice`, and `Quot.sound` are allowed. Do not
interpret the historical receipts in this archive as substitutes for
that clean replay.

## Existing verification receipts

All 59 sources are exact: 45 independent cold source recompiles and
kernel replays (32 foundation, 9 final, 3 topology transport, 1 norm
supplement), plus 14 exact shared source/object reuses from verified prior
receipts. The newly compiled modules had byte-identical objects to the
author build; no unnecessary recompile of the already audited final graph
was needed. `receipts/source-object-manifest.tsv` records the exact
source SHA256, corresponding object SHA256 (objects not included), and
provenance for each module. Each independent stage has source hashes,
strict logs and kernel logs under `receipts/`. Shared historical
manifests document the verified dependencies; they also include entries
from their original larger verification projects not present in this
archive. The artifact-level `SHA256SUMS` verifies files shipped here.

This packaging step combined independently verified immutable artifacts;
the script was syntax-checked but was not re-run as a redundant full build.
