# The root obstruction and the prefix table

In Section 6.6 the [root obstruction](Lean/RootGeneral.lean) is stated for arbitrary allowed values of the two indices. It constructs the monic formal root after reversal, proves the vanishing of its residue and gives a proper polynomial equation. The equation for an arbitrary nonzero leading coefficient is obtained by clearing denominators.

In Section 10.5.1 the [four rows](Lean/PaperAffineTable.lean) concern finite choices, translations and invertible affine changes of input. The [two examples](Lean/ExampleOrbits.lean) distinguish different orbit types. The proof includes the order of the closure and the target quantifiers. The [extension at degree 24](Lean/TranslateOpen24Physical.lean) applies to the ordinary coefficients.

The [inventory](Plan.json) retains the locations and digests of all 230 older sources and the 65 additions. Run `python -B charts.py` to check it and use the [workflow](../../.github/workflows/affine-prefix.yml) for strict compilation.
