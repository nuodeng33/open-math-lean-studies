# Actual planes and the ordered count

The [section lemma](Lean/OrderedPlaneSection.lean) spells out what follows
from an even ordered degree. The relative section may be chosen with empty
zero set, and the physical plane count is even at every generic target.
It does not establish the parity premise or provide a fixed target outside
the union.

This Linux build checks the two Chapter 4 conclusions against the same
pinned sources as the calculation in Chapter 3. The 1,222 modules include
the new application, 123 additional sources, and the dependencies in
[Chapter 4](../Chapter04), the matrix library and the polynomial program
library. The source resolver checks [each hash](Modules.json), then builds
the import graph. It uses the original binder settings on the archived
matrix library.

Use `python3 -B MonographV2/PlaneChecks/planes.py` to check the sources and
imports. The [workflow](../../.github/workflows/plane-checks.yml) compiles
the prerequisites and then the geometric argument. Completion of the
strict build is recorded separately from kernel replay.
