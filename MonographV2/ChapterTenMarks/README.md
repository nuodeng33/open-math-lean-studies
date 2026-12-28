# The seven marks and their local arrangement

These are the source calculations for Section 10.6. The [plan](Plan.json) covers 921 distinct modules including 279 shared with the [ordinary coefficient calculation](../PhysicalFive/README.md). The table of roots lists the exact scope of this build, including the vertical bound, the rational pairs, the 35 hypersurfaces indexed by triples of the seven marks and the counts on regions.

Run `python -B marks.py` to check the dependency graph and the hashes of both source trees. The [workflow](../../.github/workflows/seven-marks.yml) uses the original imports and a strict Lean 4.37.1 build. The arithmetic bound on seven marks, regularity of a particular configuration and the count on a small sphere in the three-dimensional slice are different statements.

The [joint theorem](Lean/SevenChamberJoint.lean) uses common witnesses for the program responses, five possible local counts and the numbers of vertices, edges and regions. The [vertices with four incident curves](Lean/ChamberSpecialVertices.lean), the [sphere equations](Lean/LiftedSphereEq.lean) and the [actual slice](Lean/ChamberSphereActual.lean) enter the calculation.

The [two configurations](Lean/SevenSectionFinal.lean) use the 43 free coefficients of a monic centered polynomial of degree 44. For each configuration the proof checks all 21 stacked Jacobians and gives one neighborhood on which all the corresponding inverses are defined.

The [equality case](Lean/SevenEqualityActual.lean) checks the proportionality and simplicity conditions at seven positions, including the nondivisibility needed by the two tests.
