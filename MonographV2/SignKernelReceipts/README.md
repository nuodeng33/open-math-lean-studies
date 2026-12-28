# Endpoint and moving-gap calculations

The [asymmetric block](../SignDetails/Lean/ExactMirror.lean) has exact orders 6 and 10. Its eight-product mirror satisfies the stated estimates over the full interval. The [odd lag family](../SignDetails/Lean/OddLag.lean), [coefficient recurrence](../SignDetails/Lean/FourRecurrence.lean) and [moving scale](../SignDetails/Lean/SpectrumBridge.lean) are checked against 59 original modules.

The [index](Index.json) records the exact source revision and artifact hashes for each of the 4 jobs. The checks agree on the compiler and the imported proof objects. Together they cover 63 distinct modules, 8 independent kernel batches and 15 named declarations.

Run `python -B replay.py` to check the saved results against the [independent checker](../SignKernel/independent.py) and the current sources. Run `python -B test_replay.py` for the rejection tests. These commands validate saved evidence. Rebuilding the proofs also requires Lean 4.37.1 and the locked dependencies.
