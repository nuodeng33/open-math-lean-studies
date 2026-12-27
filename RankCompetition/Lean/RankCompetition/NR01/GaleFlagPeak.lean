module

public import RankCompetition.NR01.GaleFlagInterpolation

/-!
# No local maximum of a slack ratio away from its poles
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

namespace Diagram

variable {α β : Type*} (D : Diagram α β)

variable {a b x y : α} {z l r : β}

theorem local_at (hx : D.S x z = 0) (hy : D.S y z = 0) (hne : x ≠ y)
    (hl : D.S x l = 0) (hl' : l ≠ z) (hr : D.S y r = 0) (hr' : r ≠ z) :
    D.Local z l r x y := by
  refine ⟨hl,hx,hy,hr,(D.nn _ _).lt_of_ne ?_,(D.nn _ _).lt_of_ne ?_⟩
  · intro he
    exact hl' ((D.rectangle x y l z hl hx he.symm hy).resolve_left hne)
  intro he
  exact hr' ((D.rectangle y x r z hr hy he.symm hx).resolve_left hne.symm)

theorem private_touch (hne : a ≠ b) (hb : ∃ w, D.S b w = 0) :
    ∃ w, D.S b w = 0 ∧ 0 < D.S a w := by
  obtain ⟨w,hw⟩ := hb
  by_cases ha : D.S a w = 0
  · obtain ⟨v,⟨hv,hv'⟩,_⟩ := D.row _ _ hw
    exact ⟨v,hv,(D.nn _ _).lt_of_ne fun h =>
      hv' ((D.rectangle a b v w h.symm ha hv hw).resolve_left hne)⟩
  exact ⟨w,hw,(D.nn _ _).lt_of_ne (Ne.symm ha)⟩

theorem Local.improves [Fintype β] {D : Diagram α β}
    (h : D.Local z l r x y) (hne : a ≠ b) (hb : ∃ w, D.S b w = 0)
    (hz : 0 < D.S b z) :
    D.S a z * D.S b l < D.S a l * D.S b z ∨
      D.S a z * D.S b r < D.S a r * D.S b z := by
  obtain ⟨w,hw,hp⟩ := D.private_touch hne hb
  let f := D.S b z • D.S a - D.S a z • D.S b
  have hf : f ∈ D.plane := D.plane.sub_mem (D.plane.smul_mem _ (D.mem _))
    (D.plane.smul_mem _ (D.mem _))
  have he (i : β) : f i = D.S a i * D.S b z - D.S a z * D.S b i := by
    change D.S b z * D.S a i - _ = _
    rw [mul_comm (D.S b z)]
    rfl
  by_contra! huh
  have h₀ : f z = 0 := by rw [he,sub_self]
  have hl : f l ≤ 0 := by rw [he];exact sub_nonpos.mpr huh.1
  have hr : f r ≤ 0 := by rw [he];exact sub_nonpos.mpr huh.2
  have he' := h.nonpositive hz hf h₀ hl hr w
  rw [he,hw,mul_zero,sub_zero] at he'
  exact (mul_pos hp hz).not_ge he'


end Diagram

end RankCompetition.NR01.Gale.Flag
