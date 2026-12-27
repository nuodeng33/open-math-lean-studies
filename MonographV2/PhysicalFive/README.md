# Ten analytic branches in 45 dimensions

This is the recovered predecessor of the Section 10.7 counting
argument. Its [endpoint](Lean/StructureCompetition/Physical45/FiveVerifiedFinal.lean)
concerns the strict fiber over a specified target and the analytic
continuations of its ten branches. The [plan](Plan.json) identifies the
1,278 original inputs and 122 additional modules by source hash.
The latter include the [unordered calculation](Lean/StructureCompetition/Physical45/FiveUnorderedGate.lean),
[transition lemmas](Lean/StructureCompetition/Transition45/ThreeToTen.lean),
[the square root charts](Lean/PhysicalRadicalSeven.lean), and two proposed
[connections to the ten branches](Lean/Chapter10FiveOrder.lean).
The roots and conclusions of the later eleven-count argument require
separate verification.

The [build driver](five.py) checks the source bytes and the complete
import graph before running Lean. This source recovery includes no
precompiled proof objects.

~~~sh
python3 -B MonographV2/PhysicalFive/five.py
~~~
