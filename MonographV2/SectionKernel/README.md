# Kernel replay of the relative group calculation

The [theorem](../Section47/Lean/OriginalBound481.lean) gives a surjection
from the additive group of residues modulo two onto the actual twisted
relative cohomology group in degree 25. It includes the case of a zero group.

The [Linux build](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52170793367)
identifies all 1,079 modules by a recursive fingerprint. Each of the four
replay jobs checks the complete inventory and the same terminal statements.
Their disjoint batches inspect every declaration for new axioms and run
the stock Lean 4.37.1 checker on the corresponding module names.

~~~sh
python3 -B MonographV2/SectionKernel/top.py
~~~
