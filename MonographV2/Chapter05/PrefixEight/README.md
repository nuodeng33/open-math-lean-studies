# Chapter 5 · The eight-product algebraic ceiling

The theorem `MF25.PrefixFreedom.D_eight_le56`, exported by `import PrefixEightBound`, asserts `MultiplicationBudget.AlgebraicBoundary.D 8 ≤ 56`. Its companion `D_nine_le72` gives the bound at nine products. There are no additional hypotheses. The algebraic boundary concerns real outputs of the indicated exact degree, allowing all internal cancellations.

The proof obtains an actual program with independent coefficients from `point_at_D`. The prior history count removes redundant products. `PrefixActualLedger` and `PrefixActualTrace` record the reached spaces and pivots. `PrefixSquareGap` controls repeats of a doubled leading degree. `PrefixGrowth` proves a necessary square-growth window for every prefix. `PrefixQuadratic` bounds the dimension of a parallel suffix by its symmetric rank, with a saving when its top square coefficient vanishes. The finite procedure in `PrefixCoreEval` and `PrefixPower` enumerates the legal alternatives in decreasing pivot order. `PrefixCoreList`, `PrefixCoreFee`, `PrefixCoreTrace` and `PrefixRunSound` prove its coverage. `PrefixBoundarySmall` evaluates the finite instances in the Lean kernel.

The fourth-cut rank allocation is 12 in these unrestricted tests. Every four-product history meets this allowance, by the original field-of-definition count. No family hypothesis is used.

The source closure contains 257 Lean files. Its 23 local modules account for 630 declaration and axiom-print pairs and 23 explicit kernel targets. Earlier unchanged dependencies are linked to their original source records. All permitted axiom sets are subsets of the standard Lean three.

Run `python -B verify.py --check-only` for the archived evidence. For a complete local rebuild, use `python -B verify.py --mathlib PATH_TO_MATHLIB --lean-bin PATH_TO_LEAN_BIN --build-dir NEW_DIRECTORY` with the pinned Lean 4.37.1, the stated Mathlib commit and the dependency caches available locally. Supply any extra dependency tree with `--library`. Use a new directory outside this archive.
