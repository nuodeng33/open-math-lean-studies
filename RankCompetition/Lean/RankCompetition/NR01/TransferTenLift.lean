module

public import RankCompetition.NR01.TransferTenTilt

/-! The retained vertices give independent coordinate sets on
the normalized slice and lie strictly above the cut. -/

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
lemma ratio_pos (a : Fin 10) (x : Points W b) : 0 < ratio a b x.val := by
  rw [ratio_eq]
  exact mul_pos (inv_pos.mpr (H.base_pos a)) (total_pos (fun i =>
    x.property.1.2 (a.succAbove i)) (H.crop_ne a x.property.1.1))

include H in
lemma kept_basis (x : Points W b) (ha : a ∉ active x.val) :
    BasisSet (reduced W b a) (active (crop a x.val)) := by
  have hs := congrArg Finset.card (image_active ha)
  rw [card_image_of_injective _ Fin.succAbove_right_injective,
    (H.gen.basis x.property).card,H.dim] at hs
  have det : Determines (reduced W b a) (active (crop a x.val)) := by
    rintro _ ⟨w,hw,rfl⟩ he
    have h : w + ratio a b w • (x.val-b) = 0 := by
      apply x.property.2 _ (W.add_mem hw (W.smul_mem _ x.property.1.1))
      intro j hj
      have hj' := hj
      rw [← image_active ha] at hj'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj'
      have hz := he i hi
      rw [tilt_eq,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,crop_at,crop_at] at hz
      rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mem_active.mp hj]
      linarith
    have hr := congrArg (ratio a b) h
    rw [map_add,map_smul,smul_eq_mul,map_sub,H.ratio_base,map_zero] at hr
    have hz : ratio a b w = 0 :=
      (mul_eq_zero.mp (show ratio a b w * ratio a b x.val = 0 by linarith)).resolve_right
        (H.ratio_pos a x).ne'
    rw [hz,zero_smul,add_zero] at h
    rw [h,map_zero]
  exact ⟨det.inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_pi,Fintype.card_coe,H.reduced_dim,hs])).mp det.inj⟩

include H in
theorem kept {f : V9 →ₗ[ℝ] ℝ} (hf : Reads W b a f)
    (x : Points W b) (ha : a ∉ active x.val) :
    ∃ y : V9, Feasible (reduced W b a) (crop a b) y ∧ threshold b a f < f y ∧
      BasisSet (reduced W b a) (active y) ∧ (active y).image a.succAbove = active x.val := by
  let t := (ratio a b x.val)⁻¹
  let w := t • (x.val-b)
  have hp : 0 < t := inv_pos.mpr (H.ratio_pos a x)
  have he : t * ratio a b x.val = 1 := inv_mul_cancel₀ (H.ratio_pos a x).ne'
  have hw : w ∈ W := W.smul_mem _ x.property.1.1
  have h : lifted a b w = t • x.val := by
    unfold lifted w
    rw [map_smul,smul_eq_mul,map_sub,H.ratio_base,
      show 1 - t * (ratio a b x.val - 1) = t by linarith,smul_sub,sub_add_cancel]
  have hm : crop a (lifted a b w) - crop a b ∈ reduced W b a :=
    ⟨w,hw,by rw [crop_lifted,add_sub_cancel_right]⟩
  have hz : 0 < x.val a := (x.property.1.2 a).lt_of_ne (fun h => ha (mem_active.mpr h.symm))
  have hr := hf.lifted_at hw
  rw [h,map_smul] at hm
  rw [h,map_smul,Pi.smul_apply,smul_eq_mul] at hr
  refine ⟨t • crop a x.val,⟨hm,fun i => mul_nonneg hp.le (x.property.1.2 _)⟩,
    sub_pos.mp (hr ▸ mul_pos hp hz),?_,?_⟩
  · rw [active_scaled _ hp.ne']
    exact H.kept_basis x ha
  rw [active_scaled _ hp.ne']
  exact image_active ha

end Input

end RankCompetition.NR01.Odd.Ten.CapGeometry
