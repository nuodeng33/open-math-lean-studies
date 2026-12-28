# Forty-two ordinary marked matrices

The [polynomial identities](../MarkAlternate/Lean/MarkAltPolynomial.lean) identify the ordinary coefficient matrices over the field with 2,065,961 elements. The [joint theorem](../MarkAlternate/Lean/MarkAltAll.lean) verifies all 21 pairs for each example, including the determinants and three columns of each inverse. The [separate real result](../ChapterTenMarks/Lean/SevenSectionFinal.lean) handles regularity of the local programs.

The [index](Index.json) records the exact source revision and artifact hashes for each of the 8 jobs. The checks agree on the compiler and the imported proof objects. Together they cover 47 distinct modules, 16 independent kernel batches and 99 named declarations.

Run `python -B replay.py` to check the saved results against the [independent checker](../AlternateKernel/independent.py) and the current sources. Run `python -B test_replay.py` for the rejection tests. These commands validate saved evidence. Rebuilding the proofs also requires Lean 4.37.1 and the locked dependencies.
