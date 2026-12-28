# The seven marks and their local arrangement

These are the source calculations for Section 10.6. The [plan](Plan.json) covers 921 distinct modules including 279 shared with the [ordinary coefficient calculation](../PhysicalFive/README.md). The table of roots lists the exact scope of this build, including the vertical bound, the rational pairs, the seven marked hypersurfaces and the counts on regions.

Run `python -B marks.py` to check the dependency graph and the hashes of both source trees. The [workflow](../../.github/workflows/seven-marks.yml) uses the original imports and a strict Lean 4.37.1 build. The arithmetic bound on seven marks, regularity of a particular configuration and the count on a particular two-dimensional slice are different statements.

The [joint theorem](Lean/SevenChamberJoint.lean) uses common witnesses for the program responses, five possible local counts and the numbers of vertices, edges and regions. The [vertices with four incident curves](Lean/ChamberSpecialVertices.lean), the [sphere equations](Lean/LiftedSphereEq.lean) and the [actual slice](Lean/ChamberSphereActual.lean) enter the calculation.

The [two configurations](Lean/SevenSectionFinal.lean) use the actual degree-43 equations. The proof checks both stacked Jacobians and carries all 21 continuations through the perturbation.

The [equality case](Lean/SevenEqualityActual.lean) checks the proportionality and simplicity conditions at seven positions, including the nondivisibility needed by the two tests.
