module

public import BudgetAsymptotics.Cost

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Segment
open Filter SecondTerm
open scoped Topology
noncomputable section

/-- Loss from using an integer number of copies. All arguments are
real sizes here. A width is proved positive before dividing by it. -/
theorem square_loss {m a t L e : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (ht : 20 ≤ t)
    (hl : L ≤ 2*t) (he : e ≤ 1) (hc : a*L ≤ m) (hr : (m-a*L)*t^2 ≤ m*e) :
    0 < a ∧ m ≤ 4*a*t ∧ 0 ≤ m^2 - (a*L)^2 ∧
      m^2 - (a*L)^2 ≤ a^2 * (32*e) := by
  have hg := sub_nonneg.mpr hc
  have h₀ : 2 ≤ t^2 := by nlinarith
  have hr' : (m-a*L)*2 ≤ m :=
    (mul_le_mul_of_nonneg_left h₀ hg).trans (hr.trans (mul_le_of_le_one_right hm.le he))
  have h₁ : m ≤ 4*a*t := by linarith [mul_le_mul_of_nonneg_left hl ha]
  have hp : 0 < a := lt_of_le_of_ne ha fun eq => by rw [← eq] at h₁; linarith
  have h₂ : 0 < t^2 := by linarith
  have he' : 0 ≤ e := (mul_nonneg_iff_of_pos_left hm).mp ((mul_nonneg hg h₂.le).trans hr)
  refine ⟨hp,h₁,sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) hc 2),?_⟩
  apply (mul_le_mul_iff_left₀ h₂).mp
  calc
    _ = (m + a*L) * ((m-a*L)*t^2) := by ring
    _ ≤ 2*m * (m*e) := mul_le_mul (by linarith) hr (mul_nonneg hg h₂.le) (by positivity)
    _ = m^2 * (2*e) := by ring
    _ ≤ (4*a*t)^2 * (2*e) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le h₁ 2)
      (by positivity)
    _ = _ := by ring

theorem reciprocal_bound {a m L v e : ℝ} (hm : 0 < m) (ha : 0 < a)
    (hL : 7 < L) (hv : v ≤ 7)
    (h₁ : 0 ≤ m^2 - (a*L)^2) (h₂ : m^2 - (a*L)^2 ≤ a^2 * e) :
    let B := a^2 * (L^2-L+v)
    B < m^2 ∧ L+v-e ≤ m^2 / (m^2-B) := by
  let B := a^2 * (L^2-L+v)
  have h₀ : 0 < a^2 := by positivity
  have h₃ : 0 < m^2 - B := by
    unfold B
    linarith [mul_pos h₀ (show 0 < L-v by linarith)]
  refine ⟨sub_pos.mp h₃, ?_⟩
  change L+v-e ≤ m^2 / (m^2-B)
  by_cases h : 0 ≤ L+v-e
  · apply (le_div_iff₀ h₃).mpr
    calc
      _ ≤ (L+v-e)*(a^2*(L-v+e)) := mul_le_mul_of_nonneg_left (by unfold B; linarith) h
      _ = (a*L)^2 - a^2*(v-e)^2 := by ring
      _ ≤ m^2 := by linarith [mul_nonneg h₀.le (sq_nonneg (v-e))]
  · exact (le_of_not_ge h).trans (by positivity)

theorem width_window : ∀ᶠ m : ℕ in atTop, ∀ i, active m i →
    0 < width m i ∧ covered m i < (m:ℝ)^2 ∧
    units m i + (H₀ m i-H₂ m i) - 32*roundingCost m ≤
      (m:ℝ)^2 / ((m:ℝ)^2-covered m i) := by
  filter_upwards [budget_window, unit_bounds, cost_window,
    roundingCost_zero.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0]
      with m hw hu hc hsmall hm
  intro i hi
  obtain ⟨hl,hL,_,hv⟩ := hu i hi
  obtain ⟨budget,rem⟩ := hc i hi
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hcost : 0 ≤ levelCost m := by unfold levelCost rootLevel; positivity
  obtain ⟨ha,_,h₁,h₂⟩ := square_loss hp (show 0 ≤ width m i by
    unfold width; exact mul_nonneg (size_pos m).le (by positivity)) hw.1 hL
    (le_of_lt hsmall) (budget.trans (sub_le_self _ hcost)) rem
  rw [covered_eq]
  exact ⟨ha,reciprocal_bound hp ha (by linarith [hw.1]) hv h₁ h₂⟩

end
end MultiplicationBudget.BudgetAsymptotics.Segment
