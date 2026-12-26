# Chapter 5 · The first-edition short determinants

The theorem in `SegmentTransfer/PrintedTable.lean` is `MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.PrintedSource.printed_source_determinants`. Restarting the published seed 1234 for each row gives the source determinants 455, 118, 813, 735, 609, 892, 552 and 569 modulo 1009. The formal verification reconstructs the source recurrence, proves a packed matrix product and checks both triangular factors and the diagonal product.

The two original scripts and archived text are identified by commit and SHA-256 under `receipts`. The included NumPy replay computes the individual matrices by forward and adjoint differentiation and compares the results entry by entry. The Lean scope here is the short source determinants. The larger target residues in the supplementary arithmetic log and the separately selected witnesses for the asymptotic construction are distinct records.

There are 105 Lean source files and 15 active modules. Their 905 declarations have paired collected axiom sets and explicit prints. The only axioms permitted are the standard Lean three. 15 explicit kernel targets are covered along with the original immutable upstream records.

For the integrity and evidence checks, run `python -B verify.py --check-only`. To rebuild from scratch use `python -B verify.py --mathlib PATH_TO_MATHLIB --lean-bin PATH_TO_LEAN_BIN --build-dir NEW_DIRECTORY` with Lean 4.37.1, the pinned Mathlib and the local dependency caches. Put the new directory outside the archive.
