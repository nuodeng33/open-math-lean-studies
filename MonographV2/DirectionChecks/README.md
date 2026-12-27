# The leading point and the second pencil

The [point exclusion](Lean/SecondActualNoLeading.lean) uses the
[axis assertion from 193](../Chapter03/Lean/SecondPoleLinkPeakDirection193.lean)
and the [full boundary certificate](Lean/SecondActualBoundaryCertified.lean).
All 29 field tests refer to the original lists of rows. No choice of
finite-field rational points is used in place of the field condition.

For five systems, the common argument first gives an exclusion over every
extension of the base field. The [maximal-ideal argument](Lean/SecondActualBoundaryIdeal.lean)
converts that exclusion into membership of one in the original ideal.
The [specializations](Lean/SecondActualBoundaryOriginal.lean) instantiate both
premises using the proved cases 272 and 275.

To validate the pinned inputs, run
`python3 -B MonographV2/DirectionChecks/directions.py`. The
[workflow](../../.github/workflows/direction-checks.yml) checks the Linux
build of 1,089 modules. Recovered modules are read directly from archived
proof inputs. Only new sources appear in this folder. This build is kept
separate from the independent kernel replay.
