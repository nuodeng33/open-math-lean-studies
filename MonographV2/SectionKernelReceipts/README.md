# The top relative group in Section 4.7

The [top group theorem](../Section47/Lean/OriginalBound481.lean) gives an additive
surjection from $\mathbb Z/2$ onto the degree 25 relative group of the actual
compactified union. The zero group is allowed. The [comparison theorem](../Section47/Lean/OriginalComparison481.lean)
identifies this group with a cokernel without a triangulation hypothesis.

An ordered orthonormal frame determines an orientation of its plane by its
exterior product. The ambient monomial basis fixes the orientation of the
coefficient space, so the plane orientation determines that of the orthogonal
complement. The [cover](../Section47/Lean/ActualCover481.lean) has two sheets.
The [twisted cochain model](../Section47/Lean/TwistedTarget481.lean) uses the
quotient of the relative integral cochains upstairs by pullbacks from below.
On each pair of lifts, taking the difference of the two values kills the
diagonal, realizes every integer and changes sign on exchanging the sheets.
Taking a kernel in the opposite category implements this quotient. The
introductory comments in the initial target and marked-pair files describe
their status before the two final theorems were proved.

The [independent run](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52172055908)
replayed all 1,079 modules in 39 batches. It inspected 33,874 declarations,
including 27,868 theorems. The [index](Index.json) pins the four groups
of records. All four groups checked the same twelve terminal statements
and the same source and object inventory.

~~~sh
python3 -B MonographV2/SectionKernelReceipts/replay.py
python3 -B MonographV2/SectionKernelReceipts/test_replay.py
~~~
