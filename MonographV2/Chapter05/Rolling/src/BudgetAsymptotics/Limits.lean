module

public import BudgetAsymptotics.Dyadic

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Segment
open Filter SecondTerm
open scoped Topology
noncomputable section


theorem level_atTop : Tendsto level atTop atTop :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_nat_floor_atTop.comp T_atTop)

theorem rootLevel_atTop : Tendsto rootLevel atTop atTop :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp level_atTop))

theorem inflation_one : Tendsto inflation atTop (𝓝 1) := by
  change Tendsto (fun m => 1 + 8 / rootLevel m) atTop (𝓝 1)
  simpa only [add_zero] using
    (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))).add
      ((tendsto_const_nhds (x := (8:ℝ))).div_atTop rootLevel_atTop)

theorem log_inflation_zero : Tendsto (fun m => Real.logb 2 (inflation m)) atTop (𝓝 0) := by
  simpa only [Real.logb_one, Function.comp_def] using
    (Real.continuousAt_logb (b := 2) (one_ne_zero : (1:ℝ) ≠ 0)).tendsto.comp inflation_one

theorem base_large : ∀ᶠ m : ℕ in atTop, 1 ≤ base m := by
  filter_upwards [level_atTop.eventually (eventually_ge_atTop 1),
    inflation_one.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 2)] with m hl hi hm
  have hp : 0 < inflation m := by unfold inflation rootLevel; positivity
  rw [base, le_div_iff₀ hp]
  change inflation m < 2 at hi
  nlinarith

theorem level_ratio : Tendsto (fun m => level m / T m) atTop (𝓝 1) := by
  have h := T_atTop.eventually (eventually_gt_atTop 0)
  have ht : Tendsto (fun m => 1 - 1 / T m) atTop (𝓝 (1:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop T_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [h] with m hm
    unfold level
    field_simp
    linarith [Nat.lt_floor_add_one (T m)]
  · filter_upwards [h] with m hm
    exact (div_le_one hm).mpr (Nat.floor_le hm.le)

theorem log_level_error :
    Tendsto (fun m => V m - Real.logb 2 (level m)) atTop (𝓝 0) := by
  have h := (Real.continuousAt_logb (b := 2) (one_ne_zero : (1:ℝ) ≠ 0)).tendsto.comp level_ratio
  rw [Real.logb_one] at h
  apply (show Tendsto (fun m => -Real.logb 2 (level m / T m)) atTop (𝓝 0) by
    simpa using h.neg).congr'
  filter_upwards [level_atTop.eventually (eventually_gt_atTop 0),
      T_atTop.eventually (eventually_gt_atTop 0)] with m hl ht
  unfold V
  simp only [Real.logb_div hl.ne' ht.ne', neg_sub]

theorem size_atTop : Tendsto size atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ level_atTop
  filter_upwards [level_atTop.eventually (eventually_ge_atTop 1)] with m hl
  have h := (size_bounds hl).1
  have ht := le_self_pow₀ hl (by decide : 24 ≠ 0)
  linarith

theorem negligible_power (j : ℕ) :
    Tendsto (fun m => T m ^ j / (m:ℝ)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 j one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def, T] using h

end
end MultiplicationBudget.BudgetAsymptotics.Segment
