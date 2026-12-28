# Seven positions and the local arrangement

The [equality case](../ChapterTenMarks/Lean/SevenEqualityActual.lean) gives the necessary conditions at seven positions. In both [rational examples](../ChapterTenMarks/Lean/SevenSectionFinal.lean), all 21 pairs are regular and continue on a common neighborhood. The [arrangement](../ChapterTenMarks/Lean/SevenChamberJoint.lean) concerns 35 possible triples and the actual spaces in the three-coordinate slice.

The [index](Index.json) records the exact source revision and artifact hashes for each of the 8 jobs. The checks agree on the compiler and the imported proof objects. Together they cover 921 distinct modules, 41 independent kernel batches and 412 named declarations.

Run `python -B replay.py` to check the saved results against the [independent checker](../MarkKernel/independent.py) and the current sources. Run `python -B test_replay.py` for the rejection tests. These commands validate saved evidence. Rebuilding the proofs also requires Lean 4.37.1 and the locked dependencies.
