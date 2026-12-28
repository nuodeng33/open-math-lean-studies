# Checking the archived evidence

Run `python3 -B MonographV2/check_all.py --test` from the repository root with Python 3.12. Each packet also has a separate reader and a description of its original Lean proof or calculation. The [review job](../../.github/workflows/monograph-evidence.yml) invokes the top-level script from outside the checkout to check for hidden dependence on working directories. It verifies that tracked inputs remain unchanged.

This run tests the integrated records including the 4,988-module assembly for the second pole mass, the relative group calculation, the printed preparation schedule and the line theorem with fixed lower coefficients. A successful run certifies the scope of the archived proofs. Fresh Lean and independent kernel checks have separate transcripts. The two-pole conclusion and the new degree-44 transition proofs are still in progress.
