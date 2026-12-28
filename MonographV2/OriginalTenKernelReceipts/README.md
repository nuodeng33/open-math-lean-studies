# Five original Chapter 10 calculations

The [selected conclusions](../OriginalTen/Plan.json) concern generic selection, norm bounds for shared readout, the difference between two moment tests, translated matrices and promotion across an isolated gap. Of the five specified files, one also enters the import closure of another. The [independent inventory](../OriginalTenKernel/Scope.json) therefore has four maximal files.

The [index](Index.json) records the exact source revision and artifact hashes for each of the 8 jobs. The checks agree on the compiler and the imported proof objects. Together they cover 646 distinct modules, 32 independent kernel batches and 25 named declarations.

Run `python -B replay.py` to check the saved results against the [independent checker](../OriginalTenKernel/independent.py) and the current sources. Run `python -B test_replay.py` for the rejection tests. These commands validate saved evidence. Rebuilding the proofs also requires Lean 4.37.1 and the locked dependencies.
