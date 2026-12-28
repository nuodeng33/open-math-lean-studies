# Two full affine-orbit examples

The [joint table](../InputOrbits/Lean/OrbitTable.lean) gives both exact open-image triples and strict density comparisons. The [nine determinants](../InputOrbits/Lean/OrbitHistoryFinal.lean) and the [excluded point with unit scale](../InputOrbits/Lean/PrefixWitness.lean) are included in the replay. The last density degree of each example is bounded without assigning it an exact value.

The [index](Index.json) records the exact source revision and artifact hashes for each of the 8 jobs. The checks agree on the compiler and the imported proof objects. Together they cover 360 distinct modules, 16 independent kernel batches and 146 named declarations.

Run `python -B replay.py` to check the saved results against the [independent checker](../OrbitKernel/independent.py) and the current sources. Run `python -B test_replay.py` for the rejection tests. These commands validate saved evidence. Rebuilding the proofs also requires Lean 4.37.1 and the locked dependencies.
