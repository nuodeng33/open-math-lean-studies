# The second prime in the seven-position calculation

The calculation in Section 10.6.1 uses 2,065,961 to check the differentials in the original 43 coordinates. The [model](Lean/MarkAltModel.lean) includes the change of the separation between the positions. The [joint proof](Lean/MarkAltAll.lean) checks the 21 unordered pairs for each of the two examples, their determinants and the three selected columns of the inverse. The residue calculation supplements the [real inverse theorem](../ChapterTenMarks/Lean/SevenSectionFinal.lean).

Run `python -B alternate.py` to check the [source plan](Plan.json). The [workflow](../../.github/workflows/mark-alternate.yml) builds the 46 files using Lean 4.37.1.
