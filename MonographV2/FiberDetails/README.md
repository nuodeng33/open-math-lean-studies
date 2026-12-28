# Local recovery and the full weak family

The [marked coordinate calculation](Lean/SevenRecoverLocal.lean) treats the local inverse and its differential. The [pivot calculation](Lean/SevenPivotValue.lean) checks the determinant after undoing the integer scaling in the printed coordinates.

The [weak fiber](Lean/WeakFiberSelected.lean) uses a 45-dimensional space of parameters. It lifts the 43-parameter solution used for each centered target to a regular point of the full family. The [local section](Lean/WeakFiberSection.lean) varies two parameters while keeping the target fixed. The same construction records the selected pencil.

Run `python -B details.py` to verify the [source manifest](Plan.json) and imports. The [workflow](../../.github/workflows/fiber-details.yml) uses Lean 4.37.1 with kernel trust zero.

The [two centers](Lean/BothSeed.lean) differ slightly. The tighter bound on the selected solution places it inside the original coefficient box. The [factor identities](Lean/BothFactors.lean) then transfer the estimates to the [same selected pencil](Lean/BothSelected.lean) uniformly on bounded target families.

For the [fold model](Lean/FoldRegular.lean), the proof gives a continuously differentiable local right inverse at every stated nonzero fold parameter. The [coordinate transport](Lean/FoldTransport.lean) and [readout equivalence](Lean/FoldPhysical.lean) use the original family in Section 10.11.
