# Parity of the two original pencil sums

The [first argument](Lean/FirstPeakPoleParity.lean) studies the retained
odd places of the first pencil. The [second](Lean/SecondPoleLinkPeakDirectionParity.lean)
uses the direction equations at the second pencil. The
[joint test](Lean/OrderedParityInput.lean) collects the remaining geometric
inputs in a single theorem statement.

The three inputs in that statement are the tied point exclusion,
the boundary certificate and the axis obstruction. Its conclusion is
conditional. The [build plan](Plan.json) fixes every source in the two
import closures, with 2,049 previously checked modules and 313 sources
for the joint test. Separate proof variants of the same import are never
selected together.

The [build](../../.github/workflows/pole-checks.yml) validates the recursive
source, dependency and compiler digests before reusing a compiled object.
For a source check from the repository root run
`python3 -B MonographV2/PoleChecks/poles.py`. A successful strict build
is distinct from a kernel replay.

The `--before-projections` option checks the closed set of modules independent of the nine large coefficient projections. It includes the second pencil argument. The complete graph is still verified for reachability from `OrderedParityInput` when this option is used. No conclusion depending on a deferred projection is counted by the smaller run.

The full graph includes the [integer products](../OcticProjection/Plan.json) and the proofs of all nine projections. The [workflow](../../.github/workflows/pole-checks.yml) checks the complete graph. Its endpoint is an implication with the point and direction hypotheses described above.
