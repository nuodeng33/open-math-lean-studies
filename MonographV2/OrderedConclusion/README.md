# Ordered degree and the real union

The [first mass](Lean/FirstPeakActualEven.lean) and [second mass](Lean/SecondActualEven.lean) are assertions about every enumeration of the two sets of places. [OrderedDegreeEven](Lean/OrderedDegreeEven.lean) combines the calculations in two ways. One uses the certified input implication for the two pencils. The other substitutes both masses in the degree formula.

The [real consequences](Lean/ClosedBConsequences.lean) concern the ordered fiber, the framed and unframed fillings, the actual union and compatible rotation. The [Euler application](Lean/ClosedEulerConsequences.lean) uses the same ordered degree in the point index and relative pullback statements. The existence of a single real target outside the union is a separate question. These conclusions do not decide the exact same-degree density threshold at budget six.

The [joint build](assemble.py) uses one Lean path for 5,946 distinct source modules. Every reused proof has matching object bytes and a verified dependency record. Every newly built endpoint is inspected and replayed. The [plan](Plan.json) names the inspected declarations and the digests at each root. The [workflow](../../.github/workflows/ordered-conclusion.yml) loads the parent products and regenerates the joint instance. The original inputs have their own source builds.
