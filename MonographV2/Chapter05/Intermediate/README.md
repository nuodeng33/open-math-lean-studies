# Chapter 5 · Supporting statements in the published Lean proofs

The table adds 38 named links to the existing Chapter 5 index. Its `chapter_line` column refers to the corresponding passage in the first-edition chapter source. The `line` column refers to the actual Lean source. The archive binds 532 transitive source files to 23 prior audits and 13 declaration tables. Repeated foundational inputs count once within this index. The evidence comes from prior releases.

## Three intermediate deficit estimates

For the cut argument in §5.4, `CutRanks.liminf_loss` gives the constant √(8/27) for any sequence bounded above by the algebraic boundary. The statements for the two actual boundaries are `real_liminf` and `algebraic_liminf`. They use extended real values for this normalization, which permits unbounded growth.

The other normalization multiplies the deficit by log₂(m) and divides by m². `Variations.bounds` gives the lower limit 1/(16s) for the prescribed interval of sequences, with s = 2 + 18/log₂(3/2). `ShiftProfiles.bounds` gives 1/2 on the same interval. The respective real and algebraic specializations are listed individually. Both bounds allow arbitrarily large intermediate degrees.

## Other links

The table covers the finite paths and final pair in §5.2, the layer and budget calculations in §5.3, the capped two-term consequence in §5.4, the source selection and layer recursion in §5.5, localization at two actual cuts in §5.6, directed witnesses and the terminal test in §5.9, and the integer placement and phase estimates in §5.11.

Run `python -B verify.py PATH_TO_MONOGRAPH` with the matching public Monograph source directory containing Legacy4371, ShiftProfiles and the other packages. The verifier reads all statements from their original files, recomputes the complete direct import lists, checks source hashes and historical replay coverage, and matches each theorem with its declaration row and axiom list. This check performs no fresh Lean invocation.
