# Signed degree-56 axes

For each even index from 6 to 54 both signs occur. For each odd index from
7 to 53 one positive case suffices for the reflection argument. This gives
50 plus 24 cases. The [index](Cases.json) pins their bytes. The positive
sixth case lives with the [common proof](../RealInputs/Lean/AllAxes56/Core.lean)
in [RealInputs](../RealInputs/Lean/AllAxes56/J06P.lean). The other 73 are in
[the source directory](Lean/AllAxes56).

Each module checks the center, 55 interval derivative columns and 55
preconditioned rows. The proof uses exact integers at denominator
$2^{224}$. The [generator](generate.py) computes candidate data from
the published seeds. Each instance of `AxisBox` requires a Lean proof
of the arithmetic checks.

The [driver](boxes.py) checks that the 74 cases have the specified
signed indices and the same parent graph. Ten groups independently
audit the declarations and run the stock checker. The first group
also replays the 75 shared modules.

~~~sh
python3 -B MonographV2/AxisCases/boxes.py
python3 -B MonographV2/AxisCases/generate.py --seeds MultiplicationBudget/general-degree/axes-56.txt --out /tmp/degree56-test J06P
~~~

Use the keys of Cases.json as the final arguments for a full regeneration.
The assembly of the two tails of a general line requires the scaling
and reflection arguments as well as these boxes.
