# Preparation and degree-56 axes

The two jobs use separate Lean 4.37.1 import directories.

* The rolling job checks the 671 original modules in the [preparation archive](../Chapter05/Rolling/README.md) and their import fingerprints. The 89 historical matrix inputs use their original verified declaration syntax with kernel trust zero. The printed job adds 20 distinct sources and checks the 652-module closure of the [same execution](Hundred/HundredSameTrace.lean) and the [merge threshold](Hundred/HundredMerge.lean). This closure consists of 626 previous modules and 26 extensions, six of which already occur in the archive.
* The axis job starts at [the same centered chart](../Lean/Ch6Upper/CubicLineCharts.lean). The [core](Lean/AllAxes56/Core.lean) checks the residual and interval columns of a 55-coordinate box using exact dyadic arithmetic. The [positive sixth coordinate](Lean/AllAxes56/J06P.lean) tests one of the signed cases. A certificate on one axis alone does not prove the statement for every fixed polynomial.

~~~sh
python3 -B MonographV2/RealInputs/parents.py --part rolling
python3 -B MonographV2/RealInputs/parents.py --part printed
python3 -B MonographV2/RealInputs/parents.py --part axis
~~~
