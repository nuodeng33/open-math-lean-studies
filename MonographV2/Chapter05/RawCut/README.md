# Chapter 5 · Block evaluation and the cut bound for raw weights

Section 5.1 uses `MultiplicationBudget.BudgetAsymptotics.Circuit.rectangular_floor` in `QuadraticFloor.lean`. It evaluates every polynomial through degree ⌊(m+2)²/4⌋ at budget m, including budget zero, under that same cap on the intermediate products. The theorem `floor_block_size` identifies the product of the two integer block lengths.

The main statement for §5.4 is `MultiplicationBudget.SlotResponse.raw_cut_rank` in `WeightFields.lean`. Its assumptions are a valid route, an output in the terminal register space with its specified degree and algebraically independent coefficients, and a prior cut at or before the one where we count slots.

The register basis is 1, X and the products in chronological order. The inductive relation `Coordinates` records the scalar coefficients of one factor in this basis. `WeightList` collects both factor lists for every gate before the cut, excluding the final readout. Multiplicities do not change the generated field. The number of coordinates before identifying repeated values is i² + 3i. The theorem `observed_rank` identifies the codimension of the derivations fixing a finite coefficient set with the transcendence rank of the set over the rationals. Its proof differentiates a separable minimal polynomial and extends prescribed derivatives on a transcendence basis of the finite set. The equality `charges_eq_raw` proves that the difference agrees with the derivative loss used in the route proof.

The single-gate identity `raw_increment` subtracts consecutive transcendence ranks. The universal version `raw_cut_of_trace` applies to any supplied weight list and valid trace. The cut bound uses two responses for each subsequent product. It gives the lower bound after multiplication by k+2 and the dimension bound on the actual quotient by the low-degree polynomial space. The endpoint constructs the weight and response data from the valid route.

The local closure includes 231 sources. There are 5 active modules with 88 paired declaration checks and 5 fresh named kernel replay targets. All recorded axiom sets are contained in the standard three.

Use `python -B verify.py --check-only` for the archived evidence. To rebuild use `python -B verify.py --mathlib PATH_TO_MATHLIB --lean-bin PATH_TO_LEAN_BIN --build-dir NEW_DIRECTORY` with the pinned Lean 4.37.1 and Mathlib revision, a fresh output directory outside this archive and any additional library roots supplied using `--library`.

## Independent kernel replay

Each fresh kernel receipt identifies its method. The standard command is `leanchecker -v`. The other method in this archive invokes the same official `replayFromImports` function from Lean 4.37.1's `LeanChecker` module. The source `ExactReplay.lean` checks the resolved object path against the expected path, calls the official function on exactly one module, and prints its name only on return. This avoids scanning every library for names. The caller requires a zero exit code and a successful report with the exact module name. Full offline rebuilds use the standard executable.
