# Mapping to the paper

- Sections 1–4: `MAISO4Main.lean` imports the physical tied-risk model, the
  first cap and strict comparison, the dense comparison and the stationary
  selector under their original scopes.
- Section 5: `O4V2Index.lean` collects the ordered-root frontier and the first
  attaining cap, the fixed-dimension exact algebraic-input procedure, the
  matrix sizes and the optimizer-coordinate recovery. Symmetric congruence
  computes the signature; it is not a claim to materialize the two huge sign
  tables or an implementation of the literal Descartes sign-list procedure.
- Section 5, the degree-nine example: `O4V2Global.lean` proves
  `MAIS.O4.V2.Pencil.physical_certified` for the original global frontier at
  q = 1/4 and c = 1/2 with three features in two dimensions. It includes the
  rational isolating bracket and the signed count for the selected root.
  The code keeps the branch conditions of the pencil; it does not claim every
  root of an unguarded determinant is a physical solution.
- Section 6: `MAISO4Main.lean` imports the endpoint obstruction, with the
  original fixed-sparsity limit taken before the limit of the coefficients.

Separately cited phase-cell, planar grid and cap approximation supplements
are not part of this Lean package. No unrestricted extension to other
models or numerical efficiency claim is asserted.
