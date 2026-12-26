# Chapter 5 §5.8 · Selecting disjoint sources at a reached prefix

The main file is `src/SourceCapacity.lean`. The namespace is `MultiplicationBudget.SourceCapacity`.

At each preparation let `S` be the finite set of pivots, including zero. Let `M` be its Dth largest positive element. Exactly `S.card - D` elements are positive and at most M. This count removes the zero pivot and the D−1 elements strictly above M. As the prefix grows, previously eligible pivots remain eligible.

* `available_iff` gives a necessary and sufficient condition for choosing a fresh set of the prescribed size at one stage.
* `next_choice_iff` applies after any previous legal choices of the prescribed sizes. The next choice is possible exactly when the sum of all sizes through the present request, plus D, is at most the current pivot count. The proof uses only the reached state and the previous choices.
* `source_counts_iff` characterizes the existence of all the disjoint sources for a nested sequence of reached pivot sets. The first preparation has index zero.

This is the finite source-selection part of §5.8. The schedule, source size bounds, total size requirement and probability estimates in the separate Rolling package remain separate hypotheses and conclusions. The source sizes cannot be inferred from the gate budgets alone.

The proof module contains 24 declarations, including 20 theorems. The counts include generated auxiliaries. Every declaration was inspected with `collectAxioms` and `#print axioms`. The proof module was independently replayed with `leanchecker -v`. Run `python -B verify.py --check-only` to check the archived bytes, declaration records and logs. For an independent rebuild supply `--mathlib PATH_TO_MATHLIB --lean-bin PATH_TO_BIN --build-dir NEW_DIRECTORY` with Lean 4.37.1, Mathlib revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and all dependency caches present.
