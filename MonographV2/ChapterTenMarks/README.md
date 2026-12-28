# The seven marks and their local arrangement

These are the source calculations for Section 10.6. The [first plan](Plan.json) covers 892 distinct modules including 279 shared with the [ordinary coefficient calculation](../PhysicalFive/README.md). The table of roots lists the exact scope of this build, including the vertical bound, the rational pairs, the seven marked hypersurfaces and the counts on regions.

Run `python -B marks.py` to check the dependency graph and the hashes of both source trees. The [workflow](../../.github/workflows/seven-marks.yml) uses the original imports and a strict Lean 4.37.1 build. The arithmetic bound on seven marks, regularity of a particular configuration and the count on a particular two-dimensional slice are different statements.
