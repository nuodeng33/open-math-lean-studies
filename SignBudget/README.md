# MF-01 · Sign approximation with a multiplication budget

Local Lean project for [MF-01](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-01/README.md), based on [Problem 6.3](https://arxiv.org/html/2602.05394v3#S6.SS3). The basic objects are [the program model](Lean/SignBudget/Model.lean) and [the infimum of maximum errors on the two intervals](Lean/SignBudget/Statement.lean).

## Entry points

| File | What to check |
|---|---|
| [Search](Lean/SignBudget/Search.lean) and [Main](Lean/SignBudget/Main.lean) | `MF01.positive_bound` and `MF01.positive_tendsto` give a uniform relative equivalent with coefficients chosen before the gap. |
| [OneRoot](Lean/SignBudget/OneRoot.lean) and [Witness](Lean/SignBudget/Witness.lean) | A second finite formula, its two-sided bounds and strict rational circuit witnesses. |
| [EndpointLaw](Lean/SignBudget/EndpointLaw.lean) | Fixed-budget leading terms and supermultiplicative endpoint exponents. |
| [SharpFour](Lean/SignBudget/SharpFour.lean) | `MF01.sharp_four` and `MF01.leading_constant_range` give the fourth-budget leading constant. |
| [Cost](Lean/SignBudget/Cost.lean), [Concrete](Lean/SignBudget/Concrete.lean) and [RateInterval](Lean/SignBudget/RateInterval.lean) | Shrinking gaps, explicit constructions, and accumulation rates. |

The coefficient procedures can be very large. The proofs leave open whether the double-exponential base at a fixed gap is unique and what its numerical value is. No external acceptance is claimed.

## Local checks

Use the pinned Lean toolchain and Lake manifest. From this directory run

```sh
cd Lean
lake exe cache get
python3 check.py
```

The script builds the library, checks [the listed declarations](Lean/Audit.lean) and replays each project module against its imports using `leanchecker`. See [the local verification record](checks/lean-replay.txt).

The optional Python checks use SymPy 1.14. The small examples in `reference.py` also use python-flint 0.9. Run from this directory with assertions enabled.

```sh
python3 checks/reference.py
python3 checks/four_corner.py
python3 checks/four_controls.py
```

[The asymmetric construction](notes/AsymRoots.md) credits Nima Sahraneshinsamani's four-product block. The project uses AI-assisted proof development.
