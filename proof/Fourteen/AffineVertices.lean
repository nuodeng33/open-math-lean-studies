module

public import Fourteen.Affine
public import Fourteen.Transfer

/-!
# Certifying the vertices after omitting one row

Restrict the incidence certificate to the remaining labels. They must still separate
the columns and contain a triangular witness on the five selected columns.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open NonrationalFourPolytopes

namespace Fourteen.Transfer.Certificate

variable {n m : ℕ} (C : Certificate n (Fin m))

lemma vertex_set_without {p : Fin n → Point} {L : Fin m → Form} (d : Fin m)
    (w : Fin 5 → Fin m)
    (hs : ∀ i j, i ≠ j → ∃ f, f ≠ d ∧ C.incident f i = true ∧ C.incident f j = false)
    (hw : ∀ i, w i ≠ d)
    (ht : ∀ i j, i ≤ j → C.incident (w i) (C.corners j) = decide (i < j))
    (h : ∀ f, f ≠ d → ∀ i,
      if C.incident f i then L f (hom (p i)) = 0 else 0 < L f (hom (p i))) :
    IsVertexSet (vertices p) ∧ (vertices p).card = n := by
  let retained : Certificate n {f : Fin m // f ≠ d} :=
    { incident := fun f ↦ C.incident f.val
      separates := by
        intro i j hij
        obtain ⟨f, hf, hi, hj⟩ := hs i j hij
        exact ⟨⟨f, hf⟩, hi, hj⟩
      touches := fun f ↦ C.touches f.val
      corners := C.corners
      walls := fun i ↦ ⟨w i, hw i⟩
      triangular := ht }
  exact retained.vertex_set (L := fun f ↦ L f.val) (fun f ↦ h f.val f.property)

end Fourteen.Transfer.Certificate

namespace Fourteen.AffineRepair

open Transfer

theorem vertex_set_of_other {p : Fin 14 → Point} {L : Fin 20 → Form}
    (h : ∀ f, f ≠ 16 → ∀ i, if onFace f i then L f (hom (p i)) = 0 else 0 < L f (hom (p i))) :
    IsVertexSet (vertices p) ∧ (vertices p).card = 14 :=
  table.vertex_set_without 16 walls (by decide) (by decide) triangular h

theorem vertex_set : IsVertexSet (vertices point) ∧ (vertices point).card = 14 :=
  vertex_set_of_other other

end Fourteen.AffineRepair
