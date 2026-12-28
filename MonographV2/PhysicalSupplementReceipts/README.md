# Analytic weights and finite derivative checks

The [analytic selection](../PhysicalFive/Lean/ProgramSelection.lean) applies at an arbitrary regular point of the prescribed chart. The [simultaneous construction](../PhysicalFive/Lean/SevenAnalyticCrossing.lean) gives a common ordinary neighborhood for the three continuing programs. The [original reduction](../PhysicalFive/Lean/Chapter10Legacy101.lean) and [two matrix tables](../PhysicalFive/Lean/Chapter10Matrix101Read.lean) include the checks in characteristic 101. Each mixed point has a kernel witness and the second-order coefficient survives in the cokernel.

The [four jobs](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52225068549) independently replayed all 41 additional modules and inspected 102 named results. Each job compares compiled objects against the [previous proof](../PhysicalConclusionReceipts/README.md). The combined replay covers 1,658 distinct modules in 84 batches.

Use `python -B replay.py` to verify all three sets of records together. Use `python -B test_replay.py` to test the rejection of altered evidence. The [source scope](../PhysicalSupplement/Scope.json) and [record index](Index.json) identify the current inputs.
