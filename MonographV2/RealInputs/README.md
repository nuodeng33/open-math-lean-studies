# Preparation and degree-56 axes

The two jobs use separate Lean 4.37.1 import directories.

* The rolling job checks the 671 original modules in the [preparation archive](../Chapter05/Rolling/README.md) and their import fingerprints. These inputs support further applications to the specified windows.
* The axis job starts at [the same centered chart](../Lean/Ch6Upper/CubicLineCharts.lean). The [core](Lean/AllAxes56/Core.lean) checks the residual and interval columns of a 55-coordinate box using exact dyadic arithmetic. The [positive sixth coordinate](Lean/AllAxes56/J06P.lean) tests one of the signed cases. A certificate on one axis alone does not prove the statement for every fixed polynomial.

~~~sh
python3 -B MonographV2/RealInputs/parents.py --part rolling
python3 -B MonographV2/RealInputs/parents.py --part axis
~~~
