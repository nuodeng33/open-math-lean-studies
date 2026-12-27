# Exclusion of the tied point

The [joined proof](../TiedConclusion/FirstPoleTiedCertificate.lean) establishes
`MultiplicationBudget.BReflection.Balanced.no_tied : ¬At31 tiedPoint`.
Its statement has no ideal-membership, chart or coefficient hypotheses.

The [reduction](../Chapter03/Lean/FirstPoleTiedFinalReduction.lean) takes
two inputs. One is the [unit ideal of system 019](../Compact019Receipts/README.md).
The other comprises [five further unit ideals](../TiedBigReceipts/README.md).
The first list of equations is rewritten by a proved equality before the
two inputs are applied to the reduction.

In the [joint run](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52139525078),
the two parent proofs used 1,533 distinct modules. The import closure
of the reduction supplied 761 additional modules. Lean's independent
checker replayed all 761 and the conclusion, giving 2,295 modules in
the combined environment. The two declarations in the last module use
only propositional extensionality, classical choice and quotient soundness.

The [index](Index.json) pins the exact [source and product record](Endpoint.json),
[stock checker output](Kernel.json), and [completion record](Complete.json).
To verify consistency with the original [reduction run](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52138180541),
the reader identifies changed products and recomputes which imports
needed fresh elaboration. It also checks the 32 replay batches separately
from the replay of the conclusion.

```sh
python3 -B MonographV2/TiedConclusionReceipts/replay.py
python3 -B MonographV2/TiedConclusionReceipts/test_replay.py
```
