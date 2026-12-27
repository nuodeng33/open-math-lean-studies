module

public import RankCompetition.NR01.TransferTenTilt

/-! Any feasible point of the normalized slice above the cut
returns to the original positive-normalization chart. Five
active labels already force a strict sign at the cut. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.CapGeometry
open RankCompetition.NR01.Odd.Slice

variable {W : Submodule ℝ V10} {b : V10} {a : Fin 10}

namespace Input
variable (H : Input W b)

include H in
lemma lifted_mass {w : V10} (hw : w ∈ W) (hy : ∀ i, 0 ≤ lifted a b w i) :
    0 < 1 - ratio a b w := by
  by_contra! h
  have hw0 : w = 0 := by
    apply H.ray _ hw
    intro i
    have hx := hy i
    rw [lifted,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hx
    exact hx.trans (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg h (H.pos i).le))
  rw [hw0,map_zero,sub_zero] at h
  exact one_pos.not_ge h

include H in
theorem recover {f : V9 →ₗ[ℝ] ℝ} (hf : Reads W b a f)
    {y : V9} (hy : Feasible (reduced W b a) (crop a b) y)
    (hcut : threshold b a f ≤ f y) {S : Finset (Fin 9)} (hs : S ⊆ active y) (hc : S.card = 5) :
    ∃ x : Points W b, active x.val = S.image a.succAbove := by
  obtain ⟨w,hw,he⟩ := hy.1
  have hu : crop a (lifted a b w) = y := by rw [crop_lifted,he,sub_add_cancel]
  have hp : ∀ i, 0 ≤ lifted a b w i := by
    refine cover (a := a) (P := fun i => 0 ≤ lifted a b w i) ?_ ?_
    · rw [hf.lifted_at hw,hu]
      exact sub_nonneg.mpr hcut
    intro i
    rw [← crop_at a (lifted a b w),hu]
    exact hy.2 i
  let t := 1 - ratio a b w
  have ht : 0 < t := H.lifted_mass hw hp
  let x := t⁻¹ • lifted a b w
  have hx : Feasible W b x := by
    refine ⟨?_,fun i => mul_nonneg (inv_pos.mpr ht).le (hp i)⟩
    change t⁻¹ • (w+t • b) - b ∈ W
    rw [smul_add,inv_smul_smul₀ ht.ne',add_sub_cancel_right]
    exact W.smul_mem _ hw
  have sub : S.image a.succAbove ⊆ active x := by
    unfold x
    rw [active_scaled _ (inv_pos.mpr ht).ne']
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [mem_active,← crop_at a (lifted a b w),hu,← mem_active]
    exact hs hj
  have heq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ Fin.succAbove_right_injective,hc,← H.dim]
    exact H.gen.card_le hx.1)
  have hv : (active x).card = finrank ℝ W := by
    rw [← heq,card_image_of_injective _ Fin.succAbove_right_injective,hc,H.dim]
  exact ⟨⟨x,vertex_of_card H.gen hx hv⟩,heq.symm⟩

end Input

end RankCompetition.NR01.Odd.Ten.CapGeometry
