module

public import RankCompetition.NR01.CapSmall
public import RankCompetition.NR01.GaleTenBasic

/-!
Both candidate sizes and the forty-position rules apply to one and the same labeled family.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

open CapGeometry Slice

theorem reduce40 (h : Factors (slack 40) 10) :
    ∃ (F : ℕ) (p : Fin 276) (S : Finset (Seat p)) (H : Family),
      Allowed F p S ∧ (maskSets p.val (maskOf S)).card = F ∧
      Frame (maskSets p.val (maskOf S)) ∧ Basic40 (maskSets p.val (maskOf S)) H := by
  obtain ⟨C⟩ := scene (by decide : 39 ≤ 40) h
  obtain ⟨π,p,S,he,hs⟩ := capped C.generic C.pos C.no_ray C.dim ((by decide : 39 ≤ 40).trans C.enough)
  obtain ⟨H,hH⟩ := C.basic40 π fun i => (by decide : 12 ≤ 14).trans
    (large C.generic C.pos C.no_ray C.dim ((by decide : 39 ≤ 40).trans C.enough) i)
  refine ⟨_,p,S,H,hs,?_⟩
  rw [← he]
  exact ⟨C.family_size π,frame C π,hH⟩

end RankCompetition.NR01.Odd.Ten.Verify
