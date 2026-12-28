# Nine regular preimages and the defect loci

The [nine-point theorem](../NineCharts/Lean/NinePublished.lean) brings the weighted deformation back to the original 33 parameters. The [dimension bounds](../NineCharts/Lean/DefectDimensions.lean) concern the higher defect loci.

The [index](Index.json) records the exact source revision and artifact hashes for each of the 8 jobs. The checks agree on the compiler and the imported proof objects. Together they cover 327 distinct modules, 16 independent kernel batches and 68 named declarations.

Run `python -B replay.py` to check the saved results against the [independent checker](../NineKernel/independent.py) and the current sources. Run `python -B test_replay.py` for the rejection tests. These commands validate saved evidence. Rebuilding the proofs also requires Lean 4.37.1 and the locked dependencies.
