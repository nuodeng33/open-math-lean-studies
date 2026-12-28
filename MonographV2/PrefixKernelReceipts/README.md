# Polynomial roots and affine prefixes

The [root argument](../AffinePrefix/Lean/RootGeneral.lean) treats arbitrary admissible exponents and leading coefficients. The [affine changes of variable](../AffinePrefix/Lean/AffinePrefixProgramInverse.lean) act on the complete register history in Section 10.5.1.

The [index](Index.json) records the exact source revision and artifact hashes for each of the 4 jobs. The checks agree on the compiler and the imported proof objects. Together they cover 295 distinct modules, 16 independent kernel batches and 78 named declarations.

Run `python -B replay.py` to check the saved results against the [independent checker](../PrefixKernel/independent.py) and the current sources. Run `python -B test_replay.py` for the rejection tests. These commands validate saved evidence. Rebuilding the proofs also requires Lean 4.37.1 and the locked dependencies.
