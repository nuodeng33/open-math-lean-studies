# Sign approximation in Sections 10.2–10.4

The [recurrence](Lean/FourRecurrence.lean) checks the ninth coefficient, including the case of vanishing leading coefficient. The [asymmetric block](Lean/ExactMirror.lean) records the exact endpoint orders 6 and 10 and the error bound for its eight-product mirror on the entire interval. The [odd construction](Lean/OddLag.lean) keeps the prescribed product budget. The [moving-gap estimates](Lean/SpectrumBridge.lean) use the error of the actual sign problem.

The [manifest](Plan.json) gives the Git blob identifiers of all 59 dependencies in the [fixed SignBudget project](https://github.com/nuodeng33/open-math-lean-studies/tree/672fbd9bd4749a4c46a0e2e7419a63cb2ad3377a/SignBudget/Lean). Run `python -B signs.py` to check those identifiers and the imports. The [workflow](../../.github/workflows/sign-details.yml) builds all 63 files with Lean 4.37.1.
