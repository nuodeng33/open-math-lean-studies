# Chapter 5 §5.5 · Repeated differences at a specified cut

The main file is `src/CutMultiplicity.lean`. All three statements are in `MultiplicationBudget.CutMultiplicity`.

* `differences_of_small_sumset` derives J ordered pairs with distinct endpoints and a common nonzero integer difference from the two actual pivot counts and the sumset bound.
* `differences_at_cut` measures the actual quotient dimension above degree r. The pivot hypotheses concern the given spaces V and U. For any subset A of the pivots of V above r, the theorem assumes that U has at least as many pivots as A. If the quotient dimension is at most E and E(1+3J) is strictly less than the square of the size of A, the required pairs exist.
* `actual_slot_differences` applies the result to every specified derivative trace from the proof of §5.4, using the two input slots per later multiplication. The budget m can exceed the length of the actual program. The loss is bounded by m²+4m+1−r. The independent-coefficient and degree assumptions are explicit.

The proof uses the original combinatorial arguments in Packing.Differences, Packing.Delete, Packing.Matching and the cardinal estimate in Packing.Obstruction. Their source and excerpt hashes are in `combinatorics.json`. It then proves the direct quotient and slot conclusions. The new module contains 50 declarations, including 44 theorems with generated auxiliaries. All of its declarations were checked by `collectAxioms` and `#print axioms`. The exact 230-module import closure is retained from RawCut, with matching source identities, object identities and evidence. The new proof has its own independent `leanchecker -v` check.

Use `python -B verify.py --check-only` to check the complete archive. To rebuild supply `--mathlib PATH_TO_MATHLIB --lean-bin PATH_TO_BIN --build-dir NEW_DIRECTORY` with Lean 4.37.1, Mathlib revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and all dependency caches present.
