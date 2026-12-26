# Structural Competition in Computation · Lean 4.37.1

This directory contains incremental proof checkpoints for the [first edition](https://doi.org/10.5281/zenodo.25578336). The second edition remains in preparation. These checkpoints share the pinned sources in [Monograph](../Monograph) and [StructureCompetition/Lean](../StructureCompetition/Lean).

## Evidence by chapter

| Chapter | Scope |
| --- | --- |
| [3 · Finite fields](Finite/README.md) | System 235 over the field of 31 elements, using the original twelve generators |
| [4 · Joint density](Chapter04/README.md) | Real chart closures, worst errors on the same unit sphere, the projection comparison and Taylor limits |
| [6 · Typical costs](Lean/Ch6Upper/TypicalCostActual.lean) | Proposition 6.2 and the general step for Proposition 6.7 |

From the repository root, run `python -B MonographV2/check_all.py --test` to check the saved evidence and the rejection tests. Each chapter describes its separate clean-build command. Module and declaration counts measure the checked implementation. They do not measure the proportion of the book proved.

## Chapter 6 · Typical costs

The packet follows the target space in the book. A vector belongs to this space exactly when its leading coordinate is nonzero. The cost uses actual real programs, and a gap is the complement of the closure of the entire budget image in that space.

| Result | Lean declaration | Scope |
| --- | --- | --- |
| Proposition 6.2 | [published_typical_endpoints](Lean/Ch6Upper/TypicalCostActual.lean) | Finiteness and nonemptiness of typical costs, first open image, first gap-free budget, and the rational identity criterion |
| Proposition 6.2 | [published_degree_max](Lean/Ch6Upper/TypicalCostActual.lean) | Greatest degree at which the largest typical cost fits the budget |
| Proposition 6.7, general step | [extra_product_of_boundary](Lean/Ch6Upper/TypicalExtra.lean) | Assumes the preceding algebraic boundary lies below the degree, a nonempty open image at the given budget and universal coverage at the next budget |
| Proposition 6.7, stratum | [full_cost_stratum](Lean/Ch6Upper/TypicalExtra.lean) | Under next-budget coverage the open gap equals the interior of the next cost stratum |

The three applications at degrees 32, 44 and 56 require their own construction and boundary proofs. The indicator of an open gap stays symbolic. No exact value for the gap-free degree at budget 6, 7 or 8 follows from this checkpoint.

### Evidence for typical costs

The [manifest](Evidence/Typical/manifest.json) covers 113 project sources. The seven modules in this packet have strict elaboration and independent kernel evidence. Four archived replays match both the source and the locally rebuilt main object byte for byte. The other three have local replays. [Inspect.lean](Evidence/Typical/Inspect.lean) checks the axioms of all 199 declarations, including private ones. The 138 theorem constants include generated declarations. Six selected statements also have explicit axiom reports.

The recorded object hashes connect each historical replay to its source and build. Rebuilding does not require a matching binary hash across platforms. The two checks below verify the saved evidence and run negative tests from the repository root.

```sh
python -B MonographV2/replay.py
python -B MonographV2/test_replay.py
```

For a new build, use the toolchain and Lake lock in `StructureCompetition/Lean`. Once the dependencies and their Mathlib cache are available, run the following command. Use `--packages` to select another checkout of the same locked dependencies.

```sh
python -B MonographV2/replay.py --build
```

The build uses a temporary directory, the pinned sources, strict elaboration with trust level zero, a declaration audit, and `leanchecker -v` on each of the project namespaces. Generated objects are excluded from Git.
