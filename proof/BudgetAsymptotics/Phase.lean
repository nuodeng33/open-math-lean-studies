module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics
noncomputable section

/-- The constant term in SEGMENT-TRANSFER, using the first two moments
of the seven integer widths. The argument is the phase called D there. -/
def phaseValue (N H cap d : ℝ) : ℝ :=
  1 - Real.logb 2 d - (7 - 2 * (64*d/cap)*N + (64*d/cap)^2*H)

def phaseTangent (N H cap l q d : ℝ) : ℝ :=
  -6 + q - (3/2) * (d/l-1) + 2 * (64*d/cap)*N - (64*d/cap)^2*H

private theorem below_log {l : ℝ} (a b : ℕ) (hl : 0 < l) (hb : 0 < b)
    (hp : (2:ℝ)^a * l^b ≤ 1) : (a:ℝ) / b ≤ -Real.logb 2 l := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity : 0 < (2:ℝ)^a * l^b) hp
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), Real.logb_one] at h
  exact (div_le_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)).mpr (by linarith)

private theorem tangent_bound {l d q : ℝ} (N H cap : ℝ) (hl : 0 < l) (hd : l ≤ d)
    (hq : q ≤ -Real.logb 2 l) :
    phaseTangent N H cap l q d ≤ phaseValue N H cap d := by
  have hdp := hl.trans_le hd
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hdp hl)
  have h₂ : 2/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h₃ : 0 ≤ d/l-1 := sub_nonneg.mpr ((one_le_div hl).mpr hd)
  have h₄ : Real.logb 2 (d/l) ≤ 3/2 * (d/l-1) := by
    rw [Real.logb, div_le_iff₀ (by linarith : 0 < Real.log 2)]
    nlinarith [mul_le_mul_of_nonneg_right h₂ h₃]
  rw [Real.logb_div hdp.ne' hl.ne'] at h₄
  unfold phaseTangent phaseValue
  linarith

theorem phase_interval {l r d N H cap : ℝ} (a b : ℕ) (hl : 0 < l) (hr : l < r)
    (hb : 0 < b) (hp : (2:ℝ)^a * l^b ≤ 1) (hH : 0 ≤ H)
    (left : 613/1000 ≤ phaseTangent N H cap l ((a:ℝ)/b) l)
    (right : 613/1000 ≤ phaseTangent N H cap l ((a:ℝ)/b) r)
    (h : d ∈ Set.Icc l r) : 613/1000 ≤ phaseValue N H cap d := by
  apply le_trans _ (tangent_bound N H cap hl h.1 (below_log a b hl hb hp))
  have u := sub_nonneg.mpr h.1
  have v := sub_nonneg.mpr h.2
  have hq := mul_nonneg (mul_nonneg (sq_nonneg (64/cap)) hH) (mul_nonneg u v)
  have ha := add_le_add (mul_le_mul_of_nonneg_left left v) (mul_le_mul_of_nonneg_left right u)
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hr)).mp
  unfold phaseTangent at ha ⊢
  have hq' := mul_nonneg (sub_nonneg.mpr hr.le) hq
  linear_combination ha + hq'

end
end MultiplicationBudget.BudgetAsymptotics
