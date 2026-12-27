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
The [cover](Lean/ActualCover481.lean) uses two choices of exterior
product over each plane. The [exact sequence](Lean/ActualLES481.lean)
relates the relative cochain model to a cokernel under a degree 26
vanishing condition. The [skeleton argument](Lean/SkeletonVanish481.lean)
treats spaces with a suitable filtration.

The original group bound remains open in this directory. The geometric
filtration, the local generators and the relations between them must be
checked on the space of the theorem.

~~~sh
python3 -B MonographV2/Section47/section.py --part algebra
python3 -B MonographV2/Section47/section.py --part all
~~~
