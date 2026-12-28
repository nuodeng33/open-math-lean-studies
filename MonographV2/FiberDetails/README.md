# Local recovery and the full weak family

The [marked coordinate calculation](Lean/SevenRecoverLocal.lean) treats the local inverse and its differential. The [pivot calculation](Lean/SevenPivotValue.lean) checks the determinant after undoing the integer scaling in the printed coordinates.

The [weak fiber](Lean/WeakFiberSelected.lean) uses a 45-dimensional space of parameters. It lifts the 43-parameter solution used for each centered target to a regular point of the full family. The [local section](Lean/WeakFiberSection.lean) varies two parameters while keeping the target fixed. The same construction records the selected pencil.

Run `python -B details.py` to verify the [source manifest](Plan.json) and imports. The [workflow](../../.github/workflows/fiber-details.yml) uses Lean 4.37.1 with kernel trust zero.
