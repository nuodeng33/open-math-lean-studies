# The original box for pencil selection

The guard tests in Section 10.8.1 use the original 43-slot dyadic center. This center differs from the center of the contraction proof. The earlier [comparison](../FiberDetails/Lean/BothSeed.lean) places the selected solution in the intersection. The [guard calculation](Lean/OriginalSeedGuards.lean) checks every point of the original closed box. The [link to the pencil](Lean/OriginalSeedLink.lean) identifies both factors in the program coordinates.

Run `python -B guards.py` to check the [pinned sources](Plan.json). The [workflow](../../.github/workflows/seed-guards.yml) checks all imports with Lean 4.37.1.
