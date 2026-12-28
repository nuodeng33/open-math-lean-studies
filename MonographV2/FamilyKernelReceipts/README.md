# Bound for semialgebraic prefix families

For arbitrary admissible old spaces drawn from a semialgebraic family the [two-product bound](../FamilyBound/Lean/FamilyBound.lean) retains the dimension of the parameter set. For [column spaces of matrices](../FamilyBound/Lean/FamilyBoundMatrix.lean) the incidence condition follows from semialgebraicity. The [monic case](../FamilyBound/Lean/FamilyBoundMonic.lean) gives the quoted parameter count on the closure.

The [index](Index.json) records the exact source revision and artifact hashes for each of the 8 jobs. The checks agree on the compiler and the imported proof objects. Together they cover 269 distinct modules, 16 independent kernel batches and 14 named declarations.

Run `python -B replay.py` to check the saved results against the [independent checker](../FamilyKernel/independent.py) and the current sources. Run `python -B test_replay.py` for the rejection tests. These commands validate saved evidence. Rebuilding the proofs also requires Lean 4.37.1 and the locked dependencies.
