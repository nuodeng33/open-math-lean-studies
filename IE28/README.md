# IE-28 · A twelve-node counterexample to positive diagonal nilpotence for collocation

Minrui Xu · Preprint v1 · 15 December 2026

[Problem and prior work](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/9ce314fedcf74a73e7b90248adc1af28d56243a1/linear-systems-and-elimination/IE-28/README.md)

The paper gives a classical counterexample for each stage count at least twelve, including a local uniform positive lower bound on the stiff-limit spectral radius. The proof chooses scales successively. The checks do not search for a numerical tuple. The first failing order is unknown. See the paper for credit to Sidney Holden (including the sign at eleven stages) and Danilo Hernandez.

## Replay

Run in this directory, with Python 3.9+ (standard library, assertions enabled), Git and Lean via elan. The toolchain is Lean 4.24.0. The committed Lake manifest locks mathlib at f897ebcf72cd16f89ab4577d0c826cd14afaafc7 and its dependencies.

~~~sh
python replay.py
lake exe cache get
lake build
lake env python replay.py --kernel
~~~

The first command runs four checks. The derivative and confluent checks interpolate exact rational evaluations. The residue script uses scalar series. The reciprocal-pencil script computes symbolic determinants independently and compares every coefficient in checks/tables.txt. Expected output is in evidence/. The last command re-elaborates the four local sources in dependency order with --trust=0, putting fresh objects first on LEAN_PATH. Imported libraries use their built objects. Source hashes use LF line endings.

## What Lean checks

- ResidueSign.lean — scaledMark_bounds and scaledMark_neg enclose the polynomial mark under the positive eleventh-root equation.
- Recurrence.lean — recurrence_mark_eq and recurrence_mark_neg evaluate the specified recurrence to order ten and certify its sign.
- BorderedLimit.lean — eventually_bordered_identity_fails and no_bordered_family take direct scalar convergence to the negative mark as input.
- IE28.lean — two_scale_exclusion instead takes the outer limit and rules out an inner family converging to the fixed cluster value. quadrant_root handles the reduced equation given the homogeneous lower bound and Taylor error estimate in Section 2.2.

The eight reports use only propext, Classical.choice and Quot.sound. The matrix reductions, determinant computations, derivation of the recurrence, analytic estimates, implicit functions, compactness and Theorem 1 remain outside the Lean proof. The Python checks cover finite arithmetic only. AI assistance is disclosed in the preprint.
