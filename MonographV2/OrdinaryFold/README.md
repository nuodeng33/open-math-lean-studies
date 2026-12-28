# The fold in ordinary coordinates

Section 10.11 restores leading coefficient, translation and nonzero dilation to the [normalized chart](../FiberDetails/Lean/FoldRegular.lean). The [inverse coordinates](Lean/RestoredFoldInverse.lean) and [differentials](Lean/RestoredFoldDiff.lean) give the [ordinary readout](Lean/RestoredFold.lean). The fold parameter and the leading multiplier are nonzero. Either sign of dilation is allowed.

Run `python -B folds.py` to check the [plan](Plan.json). The [workflow](../../.github/workflows/ordinary-fold.yml) checks each original import in Lean 4.37.1.
