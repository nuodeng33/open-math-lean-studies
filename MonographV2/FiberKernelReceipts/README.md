# Restored coordinates and regular fibers

The [two-dimensional fiber](../FiberDetails/Lean/WeakFiberSelected.lean) belongs to the same 45-parameter family as the selected pencil. The [original bounds](../FiberDetails/Lean/BothSelected.lean) use the comparison of the two seed centers. The [recovery of the marks](../FiberDetails/Lean/SevenRecoverLocal.lean) and the [local right inverse at nonzero fold parameter](../FiberDetails/Lean/FoldRegular.lean) use the specified open sets.

The [index](Index.json) records the exact source revision and artifact hashes for each of the 8 jobs. The checks agree on the compiler and the imported proof objects. Together they cover 671 distinct modules, 32 independent kernel batches and 39 named declarations.

Run `python -B replay.py` to check the saved results against the [independent checker](../FiberKernel/independent.py) and the current sources. Run `python -B test_replay.py` for the rejection tests. These commands validate saved evidence. Rebuilding the proofs also requires Lean 4.37.1 and the locked dependencies.
