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

The [filtration of the actual pair](Lean/Realize481.lean) gives a
point on each top simplex admitting an algebraically independent
target. The [comparison on the actual pair](Lean/OriginalComparison481.lean)
then proves vanishing in degree 26 and identifies the twisted group
with the cokernel. The [deck transformation](Lean/ActualDeck481.lean)
acts by negation on that group.

The original group bound remains open in this directory. The
[remaining relations](Lean/ActualBasis481.lean) concern the local
classes along the two free edges and the reversing loop.

~~~sh
python3 -B MonographV2/Section47/section.py --part algebra
python3 -B MonographV2/Section47/section.py --part all
~~~
