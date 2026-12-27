# Signed monomial certificates for degree 56

The [case list](../AxisCases/Cases.json) covers $6 \le j \le 54$. Each even exponent uses both signs and each odd exponent uses the positive sign, giving 74 certificates. Each box uses all 55 rows and all 55 columns. The [common proof](../RealInputs/Lean/AllAxes56/Core.lean) interprets the integer tests as exact realizability statements.

The ten [packets](Index.json) share a chart with 75 input modules. The first part includes all 75 in its kernel replay. Each of the 74 signed certificates also has a separate checker transcript. The validator checks identical shared objects, the row and column evidence, the declarations in the chart and boxes, and the axiom sets of the named results.

Run `python -B replay.py` to check the archived reports and `python -B test_replay.py` to exercise the rejection tests. The source build and independent checks are in [boxes.py](../AxisCases/boxes.py). The quantified line theorem also uses the low-degree cases and the degree-55 case.
