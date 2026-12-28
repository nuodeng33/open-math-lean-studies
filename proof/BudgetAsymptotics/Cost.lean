module

public import BudgetAsymptotics.Units

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Segment
open Filter SecondTerm
open scoped Topology
noncomputable section


theorem cost_estimate {m : ℕ} (h : 1 ≤ level m) (hr : 1 ≤ rootLevel m)
    (hl : T m ≤ 2 * level m) (ht : 0 ≤ T m) :
    levelCost m ≤ (m:ℝ) ∧
    levelCost m * T m ^ 2 ≤ (m:ℝ) * (4/rootLevel m) := by
  have hp := lt_of_lt_of_le one_pos h
  have hq := lt_of_lt_of_le one_pos hr
  have h₁ := one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ (n := 2) h)
  have h₂ : T m ^ 2 ≤ 4 * level m ^ 2 := by
    nlinarith [pow_le_pow_left₀ ht hl 2]
  unfold levelCost
  refine ⟨div_le_self (by positivity) h₁, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (m:ℝ) * (4 * level m ^ 2) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by field_simp

theorem floor_window {m : ℕ} {i : Fin 8} (hu : 0 < units m i)
    (hcost : levelCost m ≤ (m:ℝ)) :
    width m i * units m i ≤ (m:ℝ) - levelCost m ∧
    (m:ℝ) - width m i * units m i ≤ levelCost m + size m * units m i := by
  have sp := size_pos m
  have q := mul_pos sp hu
  have h₁ := (le_div_iff₀ q).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hcost) q.le))
  have h₂ := (div_lt_iff₀ q).mp (Nat.lt_floor_add_one (((m:ℝ)-levelCost m)/(size m*units m i)))
  unfold width repeats
  constructor <;> linarith

theorem cost_window : ∀ᶠ m : ℕ in atTop, ∀ i, active m i →
    width m i * units m i ≤ (m:ℝ) - levelCost m ∧
    ((m:ℝ) - width m i * units m i) * T m ^ 2 ≤ (m:ℝ) * roundingCost m := by
  filter_upwards [budget_window, unit_bounds,
    rootLevel_atTop.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0] with m hw hu hr hm
  intro i hi
  obtain ⟨ha,hb,_⟩ := hu i hi
  obtain ⟨ht,h₁,h₂,h₃,_⟩ := hw
  obtain ⟨h₄,h₅⟩ := cost_estimate h₁ hr h₂ (by linarith)
  have hu' : 0 < units m i := by linarith
  obtain ⟨h₆,h₇⟩ := floor_window hu' h₄
  have h₈ : size m ≤ 128 * T m ^ 24 :=
    (size_bounds h₁).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) h₃ 24) (by norm_num))
  have h₉ := mul_le_mul h₈ hb hu'.le (by have := size_pos m; positivity)
  refine ⟨h₆, ?_⟩
  unfold roundingCost
  have h₁₀ : (m:ℝ) * (256 * T m ^ 27 / m) = 256 * T m ^ 27 := by field_simp
  rw [mul_add, h₁₀]
  linarith only [h₅, mul_le_mul_of_nonneg_right h₇ (sq_nonneg (T m)),
    mul_le_mul_of_nonneg_right h₉ (sq_nonneg (T m))]

end
end MultiplicationBudget.BudgetAsymptotics.Segment
