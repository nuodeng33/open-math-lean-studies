# Chapter 6 · Two signs for every fixed lower polynomial

The [three final theorems](../FixedLines/Lean/AllAxes56/All.lean) give exact realizations for every polynomial of degree at most 55 with either sign of a sufficiently small degree-56 coefficient. They also give the coefficient-vector statement and a strict distance bound away from the face. The lower coefficients stay fixed throughout.

The 531-module graph consists of 149 modules from the [signed certificates](../AxisCaseReceipts/README.md) and 382 additional modules. The [joint record](Lines/Accepted.json) covers the latter in 14 kernel batches. It includes the two new builds, nine named results and an audit of 7,488 declarations. Each shared import must match its earlier compiled product.

`python -B replay.py` checks the [archived files](Index.json), including the earlier signed certificates. `python -B test_replay.py` checks rejection of damaged inputs. See [fixed_lines.py](../FixedLines/fixed_lines.py) for the independent Lean computation.
