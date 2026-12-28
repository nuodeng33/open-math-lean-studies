# First factors and the isolated gap model

The [first-factor calculation](../ClosingSections/Lean/Ch10Closure/FirstFactorMinor.lean) checks a 23 by 23 determinant. The [real remainder tests](../ClosingSections/Lean/Ch10Closure/F8Real.lean), [seed estimates](../ClosingSections/Lean/Ch10Closure/ODOriginalClosure.lean) and [pair guards](../ClosingSections/Lean/Ch10Closure/PairGuardsExact.lean) have their displayed hypotheses. In particular the comparison model has its own admissible operations.

The [index](Index.json) records the exact source revision and artifact hashes for each of the 4 jobs. The checks agree on the compiler and the imported proof objects. Together they cover 101 distinct modules, 8 independent kernel batches and 124 named declarations.

Run `python -B replay.py` to check the saved results against the [independent checker](../ClosingKernel/independent.py) and the current sources. Run `python -B test_replay.py` for the rejection tests. These commands validate saved evidence. Rebuilding the proofs also requires Lean 4.37.1 and the locked dependencies.
