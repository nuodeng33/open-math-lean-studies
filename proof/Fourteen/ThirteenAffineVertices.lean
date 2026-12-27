module

public import Fourteen.ThirteenAffine
public import Fourteen.ThirteenTransfer
public import Fourteen.AffineVertices

/-! # The thirteen-point repair is a full-dimensional vertex set -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open NonrationalFourPolytopes

namespace Thirteen.AffineRepair

open Fourteen

/-- Row 4 replaces the omitted row 3 in the triangular witness. -/
theorem vertex_set_of_other {p : Fin 13 → Point} {L : Fin 21 → Form}
    (h : ∀ f, f ≠ 3 → ∀ i,
      if Thirteen.onFace f i then L f (hom (p i)) = 0 else 0 < L f (hom (p i))) :
    IsVertexSet (Thirteen.Transfer.vertices p) ∧ (Thirteen.Transfer.vertices p).card = 13 :=
  Thirteen.Transfer.table.vertex_set_without 3 ![0, 1, 2, 18, 4]
    (by decide) (by decide) (by decide) h

theorem vertex_set :
    IsVertexSet (Thirteen.Transfer.vertices point) ∧ (Thirteen.Transfer.vertices point).card = 13 :=
  vertex_set_of_other other

end Thirteen.AffineRepair
