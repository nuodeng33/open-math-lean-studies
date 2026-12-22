module

public import ShiftProfiles.Frame

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open SecondTerm Filter Topology

variable {c γ C β δ u x : ℝ} {l j m : ℕ}

theorem short_rounds (pg : 0 < γ) (cp : 0 < C) :
    ∀ᶠ m : ℕ in atTop, 4*(20+18*(rounds (T m):ℝ))*(C+1) ≤ γ*T m := by
  have hv : Tendsto (fun m => Real.logb 2 (T m) / T m) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,one_mul,add_zero] using
      (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp T_atTop
  have hu : Tendsto (fun m : ℕ => 1/T m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop T_atTop
  have lim := ((hu.const_mul 38).add (hv.const_mul (234/growthLog))).const_mul (4*(C+1))
  simp only [mul_zero,add_zero] at lim
  filter_upwards [T_atTop.eventually_ge_atTop 1, lim.eventually (gt_mem_nhds pg)] with m ht le
  have lt : 0 < T m := by linarith
  have log : 0 ≤ Real.logb 2 (T m) := Real.logb_nonneg (by norm_num) ht
  have gp := growth_pos
  have r : (rounds (T m):ℝ) < 13*Real.logb 2 (T m)/growthLog + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have bound := mul_lt_mul_of_pos_right le lt
  field_simp at bound r
  have first := mul_lt_mul_of_pos_right r (show 0 < C+1 by positivity)
  apply le_of_mul_le_mul_left _ gp
  linarith only [first,bound]

theorem frames (h : Choice c γ C β δ l j) :
    ∀ᶠ m : ℕ in atTop, ∃ x, Frame γ C β δ l j m (T m) x := by
  have gp := h.pos
  have dp := h.tiny
  filter_upwards [T_atTop.eventually_ge_atTop 4, T_atTop.eventually_ge_atTop (j:ℝ),
    T_atTop.eventually_ge_atTop (β^(j+1)),T_atTop.eventually_gt_atTop (8/γ),
    T_atTop.eventually_gt_atTop (2/δ), T_atTop.eventually_gt_atTop (2*(C+1)),
    short_rounds gp h.large, eventually_gt_atTop 0,
    (BudgetAsymptotics.Segment.negligible_power 12).eventually
      (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))]
    with m big idx high room ratio gap size hm few
  have pos : 0 < T m := by linarith only [big]
  have above : T m ≤ T m ^ 2 := by nlinarith only [big,sq_nonneg (T m-1)]
  refine ⟨(m:ℝ)/T m^12,(div_mul_cancel₀ _ (by positivity)).symm,rfl,big,?_,?_,?_,?_,
    high,?_,size⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ (show (0:ℝ)<m by positivity)).mp few]
  · linarith only [(div_lt_iff₀ gp).mp room,mul_le_mul_of_nonneg_left above gp.le]
  · linarith only [(div_lt_iff₀ dp).mp ratio,mul_le_mul_of_nonneg_left above dp.le]
  · exact gap.trans_le above
  apply Nat.le_floor
  linarith only [idx,pos,show 0 ≤ (l:ℝ)*T m by positivity]

end
end MultiplicationBudget.ShiftProfiles
