module

public import RankCompetition.NR01.TransferTenFrame

/-! Normalization gives a bounded five-dimensional slice.
The removed coordinate is an affine functional there. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.CapGeometry
open RankCompetition.NR01.Odd.Slice

variable {W : Submodule ℝ V10} {b : V10} {a : Fin 10}

lemma ratio_eq (a : Fin 10) (b z : V10) :
    ratio a b z = (total (crop a b))⁻¹ * total (crop a z) := rfl

lemma tilt_eq (a : Fin 10) (b z : V10) :
    tilt a b z = crop a z - ratio a b z • crop a b := rfl

namespace Input
variable (H : Input W b)

include H in
lemma ratio_base (a : Fin 10) : ratio a b b = 1 := by
  rw [ratio_eq,inv_mul_cancel₀ (H.base_pos a).ne']

include H in
lemma tilt_total (a : Fin 10) (w : V10) : total (tilt a b w) = 0 := by
  rw [tilt_eq,map_sub,map_smul,smul_eq_mul,ratio_eq]
  have hp := (H.base_pos a).ne'
  field_simp
  ring

include H in
lemma tilt_kernel (a : Fin 10) {w : V10} (hw : w ∈ W) (he : tilt a b w = 0) : w = 0 := by
  have hc := sub_eq_zero.mp (show crop a w - ratio a b w • crop a b = 0 from he)
  by_cases h : ratio a b w = 0
  · exact H.crop_kernel a hw (by rw [hc,h,zero_smul])
  have hy : b - (ratio a b w)⁻¹ • w - b ∈ W := by
    rw [sub_right_comm,sub_self,zero_sub]
    exact W.neg_mem (W.smul_mem _ hw)
  exact False.elim (H.crop_ne a hy (by rw [map_sub,map_smul,hc,inv_smul_smul₀ h,sub_self]))

include H in
lemma tilt_inj (a : Fin 10) : Function.Injective ((tilt a b).comp W.subtype) := by
  intro x y h
  apply Subtype.ext
  apply sub_eq_zero.mp
  exact H.tilt_kernel a (W.sub_mem x.property y.property) (by rw [map_sub];exact sub_eq_zero.mpr h)

include H in
lemma reduced_ray (a : Fin 10) : NoRay (reduced W b a) := by
  rintro _ ⟨w,_,rfl⟩ hp
  by_contra hn
  exact (total_pos hp hn).ne' (H.tilt_total a w)

include H in
lemma reduced_dim (a : Fin 10) : finrank ℝ (reduced W b a) = 5 := by
  have h := LinearMap.finrank_range_of_inj (H.tilt_inj a)
  rw [LinearMap.range_comp,Submodule.range_subtype] at h
  exact h.trans H.dim

end Input

def Reads (W : Submodule ℝ V10) (b : V10) (a : Fin 10) (f : V9 →ₗ[ℝ] ℝ) : Prop :=
  ∀ w ∈ W, f (tilt a b w) = w a - ratio a b w * b a

theorem Input.reader (H : Input W b) (a : Fin 10) : ∃ f, Reads W b a f := by
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr (H.tilt_inj a))
  let l : V10 →ₗ[ℝ] ℝ := LinearMap.proj a - (b a) • ratio a b
  refine ⟨l.comp (W.subtype.comp g),fun w hw => ?_⟩
  have e : g (tilt a b w) = (⟨w,hw⟩ : W) := LinearMap.congr_fun hg ⟨w,hw⟩
  change (g (tilt a b w)).val a - b a * ratio a b (g (tilt a b w)).val = _
  rw [e]
  exact congrArg (fun t => w a - t) (mul_comm _ _)

def threshold (b : V10) (a : Fin 10) (f : V9 →ₗ[ℝ] ℝ) : ℝ :=
  f (crop a b) - b a

def lifted (a : Fin 10) (b w : V10) : V10 := w + (1 - ratio a b w) • b

lemma crop_lifted (a : Fin 10) (b w : V10) :
    crop a (lifted a b w) = tilt a b w + crop a b := by
  rw [lifted,map_add,map_smul,tilt_eq,sub_smul,one_smul]
  abel

lemma Reads.lifted_at {f : V9 →ₗ[ℝ] ℝ} (h : Reads W b a f) {w : V10} (hw : w ∈ W) :
    lifted a b w a = f (crop a (lifted a b w)) - threshold b a f := by
  rw [crop_lifted,map_add,h _ hw,threshold,lifted,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end RankCompetition.NR01.Odd.Ten.CapGeometry
