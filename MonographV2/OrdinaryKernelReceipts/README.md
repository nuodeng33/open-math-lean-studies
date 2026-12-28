# The restored fold in ordinary coordinates

The [original coefficient chart](../OrdinaryFold/Lean/RestoredFold.lean) permits arbitrary translation and both signs of nonzero dilation. Recovering the leading multiplier and the center is part of the proof. The bijective differential requires a nonzero fold parameter and a nonzero leading multiplier.

The [index](Index.json) records the exact source revision and artifact hashes for each of the 8 jobs. The checks agree on the compiler and the imported proof objects. Together they cover 409 distinct modules, 24 independent kernel batches and 14 named declarations.

Run `python -B replay.py` to check the saved results against the [independent checker](../OrdinaryKernel/independent.py) and the current sources. Run `python -B test_replay.py` for the rejection tests. These commands validate saved evidence. Rebuilding the proofs also requires Lean 4.37.1 and the locked dependencies.
