# Ten analytic branches in 45 dimensions

This is the recovered predecessor of the Section 10.7 counting
argument. Its [endpoint](Lean/StructureCompetition/Physical45/FiveVerifiedFinal.lean)
concerns the strict fiber over a specified target and the analytic
continuations of its ten branches. The [plan](Plan.json) identifies the
1,278 modules in this import closure by their original source hashes.
The roots and conclusions of the later eleven-count argument require
separate verification.

The [build driver](five.py) checks the source bytes and the complete
import graph before running Lean. This source recovery includes no
precompiled proof objects.

~~~sh
python3 -B MonographV2/PhysicalFive/five.py
~~~
