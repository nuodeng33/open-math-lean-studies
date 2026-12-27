# Fixed lower coefficients at degree 56

The [scaling argument](Lean/AllAxes56/Reduce.lean) treats a fixed
polynomial whose degree lies between 6 and 54. The
[list criterion](Lean/AllAxes56/Listed.lean) selects one sign for odd
indices and both signs for even indices. The [transfer](Lean/AllAxes56/Transfer.lean)
includes the existing results for degrees at most five and for exact
degree 55.

The [source reconstruction](background.py) retrieves the 451 earlier
sources by their original hashes. It reconstructs the six merged
history modules from the historical ingredients. The [driver](reduce.py)
requires the same compiled certificate interface as the signed axes.

~~~sh
python3 -B MonographV2/Boundary56/reduce.py
~~~

The end result for arbitrary fixed lower coefficients also requires the
[74 signed boxes](../AxisCases/README.md).
