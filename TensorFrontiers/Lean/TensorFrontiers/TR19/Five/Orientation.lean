module

public import TensorFrontiers.TR19.Five.Axis

/-! Kernel columns of a nonsingular projective pencil never point in opposite directions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode TensorFrontiers.TR19.Pencil Module
open scoped RealInnerProductSpace Matrix Classical

namespace TensorFrontiers.TR19.Five


abbrev U := Fin 4 → ℝ

variable {L : U →ₗ[ℝ] M}

def Regular (L : U →ₗ[ℝ] M) : Prop := ∀ x, x ≠ 0 → kernel (L x) ≠ 0

theorem initial_unit (h : Regular L) :
    ∃ e : Vec 5, ‖e‖ = 1 ∧ ∃ x, op (L x) e = 0 ∧ 0 < ⟪axis (L x), e⟫ := by
  let x : U := fun _ => 1
  have hx : x ≠ 0 := fun he => one_ne_zero (congrFun he 0)
  let v := axis (L x)
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (axis_ne (h x hx))
  refine ⟨‖v‖⁻¹ • v, ?_, x, ?_, ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv),inv_mul_cancel₀ hv.ne']
  · rw [map_smul, show op (L x) v = 0 from op_axis _, smul_zero]
  change 0 < ⟪v, ‖v‖⁻¹ • v⟫
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
  positivity

theorem no_vanishing (h : Regular L) {z : U} (hz : z ≠ 0) {e : Vec 5}
    (he : ‖e‖ = 1) (hs : op (L z) e = 0) :
    ⟪axis (L z), e⟫ ≠ 0 := by
  obtain ⟨a,ha⟩ := axis_line (h z hz) hs
  intro hb
  have h₁ : ⟪e,e⟫ = 1 := by rw [real_inner_self_eq_norm_sq,he,one_pow]
  nth_rw 1 [ha] at h₁
  rw [real_inner_smul_left,hb,mul_zero] at h₁
  exact zero_ne_one h₁

theorem same_side (h : Regular L) {x : U} {e : Vec 5} (he : ‖e‖ = 1)
    (hx : op (L x) e = 0) (hp : 0 < ⟪axis (L x),e⟫)
    {y : U} (hy : op (L y) e = 0) :
    0 ≤ ⟪axis (L y),e⟫ := by
  by_contra! hn
  let z (t : ℝ) := (1-t) • x + t • y
  have hnz (t : ℝ) : z t ≠ 0 := by
    intro hz
    have hxy : (1-t) • x = (-t) • y :=
      (eq_neg_of_add_eq_zero_left hz).trans (neg_smul t y).symm
    have q := congrArg (fun u : U => ⟪axis (L u),e⟫) hxy
    simp only [map_smul,axis_smul,real_inner_smul_left,neg_sq] at q
    by_cases h0 : t = 0
    · simp [h0] at q
      exact ne_of_gt hp q
    have ht := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h0) hn
    exact ht.not_ge (q ▸ mul_nonneg (sq_nonneg _) hp.le)
  have hc : Continuous (fun t => ⟪axis (L (z t)),e⟫) := by
    have hL := L.continuous_of_finiteDimensional
    have hZ : Continuous z := by unfold z;fun_prop
    exact (axis_continuous.comp (hL.comp hZ)).inner continuous_const
  obtain ⟨t,ht⟩ := intermediate_value_univ 1 0 hc
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by simpa [z] using hn.le,by simpa [z] using hp.le⟩)
  exact no_vanishing h (hnz t) he (by
    simp only [z,map_add,map_smul,op_add,op_smul,hx,hy,smul_zero,add_zero]) ht

theorem pole (h : Regular L) :
    ∃ e : Vec 5, ‖e‖ = 1 ∧
    ∀ y, y ≠ 0 → axis (L y) + ‖axis (L y)‖ • e ≠ 0 := by
  obtain ⟨e,he,x,hx,hp⟩ := initial_unit h
  refine ⟨e,he,fun y hy hz => ?_⟩
  have hn := norm_pos_iff.mpr (axis_ne (h y hy))
  have hh : op (L y) e = 0 := by
    have h₁ := congrArg (op (L y)) hz
    rw [map_add,map_smul,op_axis,zero_add,map_zero] at h₁
    exact (smul_eq_zero.mp h₁).resolve_left hn.ne'
  have hs := same_side h he hx hp hh
  have heq := congrArg (fun w : Vec 5 => ⟪w,e⟫) hz
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he,
    one_pow,mul_one,inner_zero_left] at heq
  linarith only [hs,hn,heq]

end TensorFrontiers.TR19.Five
