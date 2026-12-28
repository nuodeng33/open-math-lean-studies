module

public import StructureCompetition.Angular.TurnCubic

/-! The determinant changes sign only twice on the positive chart, with the second crossing at the golden ratio conjugate. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {φ : ℝ → ℝ} {η t : ℝ}

structure Crossings (a : ℝ) : Prop where
  left : 0<a
  right : a<golden
  rising : ∀ t∈Ioo 0 a, 0<sixDet t
  falling : ∀ t∈Ioo a golden, sixDet t<0
  rising_again : ∀ t>golden, 0<sixDet t
  zero : sixDet a=0
  golden_zero : sixDet golden=0

theorem turn_roots : ∃ a, Crossings a := by
  obtain ⟨c,⟨hc₁,hc₂⟩,hc,h₁,h₂⟩ := cubic_root
  have hi : ContinuousOn ratioDiff (Icc (1/10) golden) :=
    continuousOn_id.sub (continuousOn_const.div continuousOn_id (fun x hx =>
      (show x≠0 by linarith only [hx.1])))
  obtain ⟨a,⟨ha,hu⟩,he⟩ := intermediate_value_Ioo golden_bounds.1.le hi
    (show c∈Ioo (ratioDiff (1/10)) (ratioDiff golden) by
      rw [golden_ratio]
      refine ⟨?_,by linarith only [hc₂]⟩
      unfold ratioDiff
      linarith only [hc₁])
  have hp : 0<a := by linarith only [ha]
  refine ⟨a,hp,hu,?_,?_,?_,?_,?_⟩
  · rintro t ⟨ht,ht'⟩
    have hv := (ratio_strict ht ht').trans_eq he
    rw [determinant_identity ht.ne']
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity)
      (by linarith only [hv,hc₂])) (h₁ _ hv)
  · rintro t ⟨ht,ht'⟩
    have hz := hp.trans ht
    have hv := he.symm.trans_lt (ratio_strict hp ht)
    have hh := (ratio_strict hz ht').trans_eq golden_ratio
    rw [determinant_identity hz.ne']
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity)
      (by linarith only [hh])) (h₂ _ hv)
  · intro t ht
    have hz := golden_pos.trans ht
    have hv := golden_ratio.symm.trans_lt (ratio_strict golden_pos ht)
    rw [determinant_identity hz.ne']
    exact mul_pos (mul_pos (by positivity) (by linarith only [hv]))
      (h₂ _ (by linarith only [hv,hc₂]))
  · rw [determinant_identity hp.ne',he,hc,mul_zero]
  rw [determinant_identity golden_pos.ne',golden_ratio,neg_add_cancel,mul_zero,zero_mul]

theorem SixLift.derivative_sign (h : SixLift η φ) (t : ℝ) :
    (0<deriv φ (arctan t) ↔ 0<sixDet t) ∧
      (deriv φ (arctan t)<0 ↔ sixDet t<0) := by
  have he := h.determinant t
  have hp := norm_pos_iff.mpr (sextic_ne h.positive (chart_ne t))
  have hs : 0<(1:ℝ)/(1+t^2) := by positivity
  constructor
  · conv_rhs => rw [←mul_pos_iff_of_pos_left h.positive,←he,
      mul_pos_iff_of_pos_left (sq_pos_of_pos hp),mul_pos_iff_of_pos_right hs]
  conv_rhs => rw [←mul_lt_mul_iff_right₀ h.positive,←he,mul_zero]
  rw [←mul_zero (‖sextic η (chartPoint t)‖^2),mul_lt_mul_iff_right₀ (sq_pos_of_pos hp),
    ←zero_mul (1/(1+t^2)),mul_lt_mul_iff_left₀ hs,zero_mul,mul_zero]

end
end StructureCompetition.Angular
