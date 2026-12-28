# Chapter 10 matrix tables

Run `python -B replay.py` with Python 3.10 or later. The script reads the [Lean data](../PhysicalFive/Lean) directly. To compare the printed five-mark tables against the same calculation, use `python -B replay.py --tex physical-full.tex` with the path to the second edition source. Run `python -B test_replay.py` to test rejection of changed inputs.

* At 421 the verifier unpacks 39 nine-bit entries per word. It multiplies all 21 pairs of matrices and extracts the two minors on the same input columns used in the real chart. Their determinants before a permutation of the mixed centers are 145 and 178.
* At 2917 it checks the real intervals for the quintic, the affine equation, its elimination with the quadratic equation, the leading coefficients and the possible residues. It multiplies all 60 pairs of matrices and evaluates the derivative of the shape numerator on column 15 of the inverse. For both orders of each pair and all three scale residues the four velocities agree. Their squares give forty distinct nonzero residues.

This independent calculation uses rational and integer arithmetic. The Lean proofs identify the matrices with the derivatives and transfer the results to the real fiber.
