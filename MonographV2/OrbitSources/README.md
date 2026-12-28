# Reconstructing the affine-orbit matrices

Run `python -B replay.py` with Python 3.11 or later. It uses the standard library. The [arithmetic](arithmetic.py) performs polynomial arithmetic over the integers, fraction-free elimination for determinants and exact inversion modulo 101. The result is a byte comparison with 37 files of the [Lean source plan](../InputOrbits/Plan.json).

* [One product](middle.py) forms the polynomial and the first variation at degrees 20 and 32. It tests the pure power identities and recomputes the two evaluation matrices.
* [Two products](higher.py) differentiates the displayed parameterizations at degrees 34 and 56, retaining the input change and leading coefficient.
* [Signed minors](exact.py) constructs the coefficient tables printed in Section 10.5.2. It also generates the integral triangular factors used to check the nine determinants, including the zero obtained by omitting the translation at degree 20.

Lean verifies the [integral row identities](../InputOrbits/Lean/OrbitHistoryCore.lean) and the [nine results](../InputOrbits/Lean/OrbitHistoryFinal.lean). Its [rank argument](../InputOrbits/Lean/OrbitOpenResidue.lean) uses the evaluation matrices directly. The [two density comparisons](../InputOrbits/Lean/OrbitTable.lean) do not use a Python determinant as a premise.

Run `python -B test_replay.py` to test detection of changes to each generated file and its corresponding source digest.
