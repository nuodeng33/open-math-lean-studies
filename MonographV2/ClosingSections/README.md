# First factor and isolated gap calculations

The [source plan](Plan.json) includes the first-factor derivative minor, pair guards, the directional seed, the comparison model and the Jacobian tests in Sections 10.8 and 10.11. It combines the original theorem files with subsequent source updates. Each root must pass its full import closure. Run `python -B closing.py` to check this inventory. The [build](../../.github/workflows/closing-sections.yml) uses Lean 4.37.1 and kernel trust level zero.

The [real comparison](Lean/Ch10Closure/F8Real.lean) uses the full integral and the list of remainders. The [gap calculation](Lean/Ch10Closure/ODOriginalClosure.lean) imports the original residual and interval estimates. The [pair calculation](Lean/Ch10Closure/PairD5Exact.lean) uses the exact coefficients.
