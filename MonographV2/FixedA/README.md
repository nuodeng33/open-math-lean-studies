# Chapter 2 · A fixed general triple

The [source manuscript](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/README.md#L5) specifies a **general** fixed triple $(K,a,b)$ with $K>0$. Its [stationary equations](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-quadric-infinity.md#L3) retain four high rows. There is no assertion that every prescribed positive triple has a nonempty admissible slice.

The [general argument](FixedAPrinciple.lean) takes any nonzero joint rational polynomial. A single nonvanishing evaluation lets us freeze the last coordinates and obtain a nonzero polynomial in the first three. Its nonzero locus with positive first coordinate is open and dense relative to $K>0$. At each such triple, the same evaluation of the remaining coordinates witnesses a nonzero polynomial on that slice.

[FixedA.lean](FixedA.lean) specializes this argument to the [original 34 labels](../EditionOne/Chapter02/src/AQuadricParam/Variables.lean#L13). The namespace is `MultiplicationBudget.FixedA`. The theorem `fixed_triple` selects the open set of triples before selecting any of the remaining 31 labels. It uses the same principal open in those labels for all conclusions. The result covers the 22 distinct complex solutions, the 22 affine stationary points, real nondegeneracy, both real index formulas and the saddle bounds. It makes no claim about the three remaining equations of the full chart.

## Checks

Run these commands from the repository root with Python 3.11 or newer.

~~~sh
D=MonographV2/FixedA
python3 -B "$D/check_fixed.py"
python3 -B "$D/test_fixed.py"
python3 -B "$D/check_fixed.py" --verify "$RECEIPT" --sha "$SHA256"
python3 -B "$D/test_fixed.py" --verify "$RECEIPT" --sha "$SHA256"
~~~

The [driver](check_fixed.py) validates the entire original inventory of 230 modules with [EditionReplay](../EditionReplay/original.py), then follows the imports of the new theorem. The [source map](SourceMap.json) identifies its exact 198 earlier modules and the two new ones. The checker assigns this graph the separate name `FixedA`. The five earlier graph sizes remain unchanged.

The [workflow](../../.github/workflows/fixed-a.yml) compiles all 200 modules at trust zero, checks their declarations and calls the stock verbose Lean checker on eight batches. A local Linux run needs an unused absolute output path outside the checkout, a Lean 4.37.1 binary directory and the pinned packages. Source checks alone do not certify that the final theorem has passed.

~~~sh
python3 -B "$D/check_fixed.py" --work "$OUT" --packages "$PACKAGES" --bin "$BIN"
~~~
