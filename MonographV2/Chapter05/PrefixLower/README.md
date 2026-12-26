# Chapter 5 · Lower bounds on the dimension of a prefix family

The entry point is `PrefixFourthCut.lean`, in the namespace `MF25.PrefixFreedom`. The two theorems `lower_at_algebraic_floors` and `lower_at_real_floors` in `PrefixFloors.lean` impose necessary dimensions for open images. Each number applies at all degrees at least the displayed floor.

| Budget | Degree floor | Required dimension | Lower degree floor | Required dimension |
|---|---|---|---|---|
| 6 | 32 | 9 | 30 | 6 |
| 7 | 44 | 9 | 42 | 5 |
| 8 | 56 | 5 | 55 | 5 |
| 9 | 72 | 6 | 70 | 5 |
| 10 | 88 | 6 | 85 | 4 |
| 11 | 108 | 6 | | |

The theorem `fourth_cut_outputs` in `PrefixFourthCut.lean` identifies the two image descriptions at every degree greater than 16. A program stopping by gate four cannot reach those degrees. A productive prefix of length less than four can be extended with zero products to reach exactly four gates, and the continuation can have arbitrary intermediate degrees.

`two_parameters_nowhere_dense` rules out a dense image even on a nonempty open patch for any semialgebraic family of dimension at most two in the last two columns. The kernel checks the recurrence at the actual recorded cut and the terminal rank obstruction. The public model allows an arbitrary continuation, with choices that need not vary continuously.

The separate absolute bounds `D_seven_le44`, `D_eight_le56`, `D_nine_le72` and `D_ten_le88` hold for the unrestricted algebraic boundary without a dimension restriction. This archive covers the necessity arguments. The family witnesses and full minima have a separate entry point.

The 351-source closure contains 61 active modules, 3802 complete declaration checks, and 57 successful named kernel replay targets. Every observed axiom is among the three standard Lean axioms.

Use `python -B verify.py --check-only` for an offline check of the archived evidence. For a full rebuild supply `--mathlib PATH_TO_MATHLIB --lean-bin PATH_TO_LEAN_BIN --build-dir NEW_DIRECTORY`, the pinned revisions, local library caches and any additional library roots using `--library`.

## Independent kernel replay

Each fresh kernel receipt identifies its method. The standard command is `leanchecker -v`. The other method in this archive invokes the same official `replayFromImports` function from Lean 4.37.1's `LeanChecker` module. The source `ExactReplay.lean` checks the resolved object path against the expected path, calls the official function on exactly one module, and prints its name only on return. This avoids scanning every library for names. The caller requires a zero exit code and a successful report with the exact module name. Full offline rebuilds use the standard executable.
