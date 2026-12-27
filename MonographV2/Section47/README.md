# Auxiliary calculation in Section 4.7

This directory tracks the integral local coefficient calculation in the
first edition. It is separate from the [construction on the original
planes](../PlaneKernelReceipts/README.md). The direct argument for the
section does not require this group calculation.

The [generation criterion](Lean/TwistedGeneration481.lean) includes the
zero group. The [minor calculation](Lean/FullMinor481.lean) concerns the
orientation of a frame. The [marked pair](Lean/MarkedPair481.lean) uses
the actual closed union and the drop locus. The [relative cochain
model](Lean/TwistedTarget481.lean) specifies the intended top group.
The comparison and quotient statements there are definitions of open
goals. A successful build of these inputs alone establishes neither one.

~~~sh
python3 -B MonographV2/Section47/section.py --part algebra
python3 -B MonographV2/Section47/section.py --part all
~~~
