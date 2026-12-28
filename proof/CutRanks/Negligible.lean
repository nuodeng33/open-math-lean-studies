module

public import CutRanks.OneCut

@[expose] public section
namespace MultiplicationBudget.CutRanks
open Polynomial
noncomputable section

open ReverseBounds Filter
open scoped Topology

theorem small_tolerance : Tendsto tolerance atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => 1 + 1/(m:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have le := (Real.continuousAt_logb (b := 2) (one_ne_zero : (1:ℝ) ≠ 0)).tendsto.comp h
  rw [Real.logb_one] at le
  apply le.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  change Real.logb 2 (1+1/(m:ℝ)) = _
  have pos : (m:ℝ) ≠ 0 := by positivity
  unfold tolerance level
  rw [show 1+1/(m:ℝ)=((m:ℝ)+1)/m by field_simp,Real.logb_div (by positivity) pos,
    Nat.cast_add,Nat.cast_one]

theorem breadth_limit : Tendsto breadth atTop (𝓝 2) := by
  unfold breadth
  simpa only [mul_zero,add_zero] using
    ((small_tolerance.const_mul 2).const_add 2)

lemma roof_log {m : ℕ} (hm : 0 < m) :
    level (roof m) = level 16 + 6*Real.logb 2 (Real.sqrt m) := by
  rw [roof,level_mul (by decide) (by positivity)]
  have h : level (m^3) = 3 * level m := by
    unfold level
    rw [Nat.cast_pow,Real.logb_pow]
    norm_num
  have eq : 2*Real.logb 2 (Real.sqrt m) = level m := by
    have h' := Real.logb_pow 2 (Real.sqrt m) 2
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h'
    unfold level
    norm_cast at h'
    exact h'.symm
  linarith

theorem negligible (a : ℝ) :
    Tendsto (fun m : ℕ => (10+a^2*level (roof m))/Real.sqrt m) atTop (𝓝 0) := by
  have hs : Tendsto (fun m : ℕ => Real.sqrt m) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h₁ := (tendsto_const_nhds (x := 10+a^2*level 16)).div_atTop hs
  have h₂ := ((Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp hs).const_mul
    (6*a^2)
  have h := h₁.add h₂
  simp only [mul_zero,add_zero,one_mul,pow_one,Function.comp_apply] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [roof_log hm]
  ring

lemma fit_sqrt {a : ℝ} (ha : 6*a^2 < 1) :
    ∀ᶠ m : ℕ in atTop, 2*(a*Real.sqrt m)^2*breadth m ≤ 2*(m:ℝ)/3 := by
  have h := breadth_limit.const_mul (2*a^2)
  filter_upwards [h.eventually (gt_mem_nhds (show 2*a^2*2 < 2/3 by linarith))] with m hm
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_right hm.le (Nat.cast_nonneg (α := ℝ) m)]

end
end MultiplicationBudget.CutRanks
