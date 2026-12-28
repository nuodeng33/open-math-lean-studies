# Two products after a family of prefixes

The [general dimension bound](Lean/FamilyBound.lean) proves (B1) of Section 10.5.2 for a semialgebraic family of old register spaces. The statement permits the choice of the old space and both new products to depend on the target. The argument uses the closure of the image in the ordinary real coefficients at the required degree.

The [matrix formulation](Lean/FamilyBoundMatrix.lean) derives the incidence condition for the column spaces of an arbitrary semialgebraic family of matrices, including projector matrices. The [monic parameter count](Lean/FamilyBoundMonic.lean) removes the leading scale and the redundant constant.

Run `python -B families.py` to check the [source plan](Plan.json). The [workflow](../../.github/workflows/family-bound.yml) checks the two-product argument together with the original dimension and incidence lemmas.
