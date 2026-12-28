# Root bounds on the original pencil box

The [interval enlargement](../SeedGuards/Lean/OriginalSeedFrame.lean) retains all points in the original closed box. The [two brackets, signs and ratio test](../SeedGuards/Lean/OriginalSeedGuards.lean) and the [real pencil](../SeedGuards/Lean/OriginalSeedLink.lean) are checked there. No equality between the two dyadic centers is used.

The [index](Index.json) records the exact source revision and artifact hashes for each of the 8 jobs. The checks agree on the compiler and the imported proof objects. Together they cover 448 distinct modules, 24 independent kernel batches and 15 named declarations.

Run `python -B replay.py` to check the saved results against the [independent checker](../GuardKernel/independent.py) and the current sources. Run `python -B test_replay.py` for the rejection tests. These commands validate saved evidence. Rebuilding the proofs also requires Lean 4.37.1 and the locked dependencies.
