# The original second mass and the intermediate degree

The [two conclusions](../SecondAssembly/Lean/SecondActualEven.lean) apply the certified
boundary and axial direction tests to the second pencil. Every enumeration gives
an even total mass. The parity formula for the second pencil and the degree
of the quarter twist then give an even intermediate degree. The ordered degree
also depends on the first pencil.

The [three parent replays](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52158461501)
cover 1,984 distinct modules in 95 batches. The [joint application](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52163931340)
checks all 650 overlaps between the 1,089 direction modules and the 1,651 modules
under the second pencil. The remaining 106 direction modules and the new endpoint
passed four additional stock checker batches. The [index](Index.json) records
the four archives for all 2,091 modules. Both final statements use only
propositional extensionality, classical choice and quotient soundness.

~~~sh
python3 -B MonographV2/SecondMassReceipts/replay.py
python3 -B MonographV2/SecondMassReceipts/test_replay.py
~~~
