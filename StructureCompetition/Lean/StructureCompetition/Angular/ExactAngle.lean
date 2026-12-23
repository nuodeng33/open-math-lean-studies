module

public import StructureCompetition.Angular.SixIntervals

/-! The minimum at the golden slope has an exact cosine and lies strictly between π/2 and π. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {φ : ℝ → ℝ} {η t : ℝ}

theorem golden_V : 0<sixV golden := by
  have hg := golden_pos
  exact mul_pos (sq_pos_of_pos hg) (sub_pos.mpr
    (pow_lt_one₀ hg.le golden_bounds.2 (by decide : 2≠0)))

theorem golden_P : sixP golden= -10*Real.sqrt 5*sixV golden := by
  have he : Real.sqrt 5=2*golden+1 := by unfold golden;ring
  rw [he,sixP,sixV]
  linear_combination (golden^4-11*golden^3+9*golden-1)*golden_relation

theorem golden_norm (η : ℝ) :
    ‖sextic η (chartPoint golden)‖=Real.sqrt (500+η^2)*sixV golden := by
  have hp := golden_V
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [Complex.sq_norm,Complex.normSq_apply,chart_re,chart_im,golden_P,
    mul_pow (Real.sqrt (500+η^2)),Real.sq_sqrt (by positivity)]
  linear_combination 100*sixV golden^2*(Real.sq_sqrt (by norm_num : (0:ℝ)≤5))

theorem SixLift.cosine (h : SixLift η φ) :
    cos (φ bend)= -10*Real.sqrt 5/Real.sqrt (500+η^2) := by
  have he := (chart_directed h.toLift (sextic_planar η) golden).re
  rw [chart_re,golden_norm,golden_P] at he
  rw [bend,eq_div_iff (by positivity)]
  apply mul_right_cancel₀ golden_V.ne'
  linarith only [he]

theorem SixLift.angle_bounds (h : SixLift η φ) : φ bend∈Ioo (π/2) π := by
  have hv := h.first (show bend∈Ioo 0 (π/4) from ⟨bend_pos,bend_lt⟩)
  refine ⟨?_,hv.2⟩
  by_contra! hh
  have hp := Real.cos_nonneg_of_mem_Icc (show φ bend∈Icc (-(π/2)) (π/2) from
    ⟨by linarith only [hv.1,pi_pos],hh⟩)
  rw [h.cosine] at hp
  exact hp.not_gt (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num)
    (by positivity)) (by positivity))

end
end StructureCompetition.Angular
