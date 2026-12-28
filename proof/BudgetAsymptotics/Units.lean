module

public import BudgetAsymptotics.Rounded

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Segment
open Filter SecondTerm
open scoped Topology
noncomputable section

theorem budget_window : ∀ᶠ m : ℕ in atTop,
    20 ≤ T m ∧ 1 ≤ level m ∧ T m ≤ 2 * level m ∧ level m ≤ T m ∧
    V m ≤ T m / 2 ∧ 0 ≤ Real.logb 2 (inflation m) ∧ Real.logb 2 (inflation m) ≤ 1 := by
  have hv := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp T_atTop
  have hv' : Tendsto (fun m => V m / T m) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,one_mul,add_zero,V] using hv
  filter_upwards [T_atTop.eventually (eventually_ge_atTop 20),
    level_atTop.eventually (eventually_ge_atTop 1),
    hv'.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    log_inflation_zero.eventually (gt_mem_nhds zero_lt_one)] with m ht hl hv hi
  have hp : 0 < T m := by linarith
  have hlt : T m < level m + 1 := Nat.lt_floor_add_one _
  have hf : 1 ≤ inflation m := by unfold inflation rootLevel; exact le_add_of_nonneg_right (by positivity)
  refine ⟨ht,hl,by linarith,Nat.floor_le hp.le,?_,Real.logb_nonneg (by norm_num) hf,le_of_lt hi⟩
  change V m / T m < 1/2 at hv
  linarith [(div_lt_iff₀ hp).mp hv]

theorem phase_log_bounds {m : ℕ} (hm : 1 ≤ base m) :
    -3 ≤ Real.logb 2 (phase m) ∧ Real.logb 2 (phase m) ≤ 0 := by
  have h := phase_range hm
  have hd : (1:ℝ)/2^3 ≤ phase m := by linarith [h.1]
  have hc : phase m ≤ 1 := by linarith [h.2]
  have hp : 0 < phase m := lt_of_lt_of_le (by norm_num) hd
  have h₂ : (1:ℝ) < 2 := by norm_num
  have lb := Real.logb_le_logb_of_le h₂ (by norm_num) hd
  have ub := Real.logb_le_logb_of_le h₂ hp hc
  rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_pow,
      Real.logb_self_eq_one h₂, Real.logb_one] at lb
  rw [Real.logb_one] at ub
  exact ⟨by norm_num at lb; exact lb, ub⟩

theorem unit_bounds : ∀ᶠ m : ℕ in atTop, ∀ i, active m i →
    T m / 2 ≤ units m i ∧ units m i ≤ 2 * T m ∧
    0 ≤ H₀ m i - H₂ m i ∧ H₀ m i - H₂ m i ≤ 7 := by
  filter_upwards [base_large, budget_window, eventually_gt_atTop 0] with m hm hw hm'
  intro i hi
  obtain ⟨ht,hl,_,hlt,hv,hlo,hup⟩ := hw
  obtain ⟨hp,hq⟩ := phase_log_bounds hm
  obtain ⟨h₀,h₁,h₂⟩ := moments hm hi
  have hpl := lt_of_lt_of_le one_pos hl
  have h₃ := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hl
  have h₄ : Real.logb 2 (level m) ≤ V m := Real.logb_le_logb_of_le (by norm_num) hpl hlt
  unfold units
  rw [depth_identity hm' hpl]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def levelCost (m : ℕ) : ℝ := (m:ℝ)/(rootLevel m * level m ^ 2)

def repeats (m : ℕ) (i : Fin 8) : ℕ :=
  ⌊((m:ℝ) - levelCost m) / (size m * units m i)⌋₊

def width (m : ℕ) (i : Fin 8) : ℝ := size m * repeats m i

/-- The width produced by the long and free chains, before covering any
unused cells or the final interval. -/
def chainBudget (m : ℕ) (i : Fin 8) : ℝ := width m i * (units m i - 1)

def covered (m : ℕ) (i : Fin 8) : ℝ :=
  chainBudget m i ^ 2 + width m i ^ 2 * (H₀ m i - H₂ m i) + width m i * chainBudget m i

theorem covered_eq (m : ℕ) (i : Fin 8) :
    covered m i = width m i ^ 2 * (units m i ^ 2 - units m i + (H₀ m i - H₂ m i)) := by
  unfold covered chainBudget
  ring

def roundingCost (m : ℕ) : ℝ := 4 / rootLevel m + 256 * T m ^ 27 / m

theorem roundingCost_zero : Tendsto roundingCost atTop (𝓝 0) := by
  have h₁ := (tendsto_const_nhds (x := (4:ℝ))).div_atTop rootLevel_atTop
  have h₂ := (negligible_power 27).const_mul 256
  change Tendsto (fun m => 4 / rootLevel m + 256 * T m ^ 27 / m) atTop (𝓝 0)
  simpa only [mul_zero,add_zero,← mul_div_assoc] using h₁.add h₂

end
end MultiplicationBudget.BudgetAsymptotics.Segment
