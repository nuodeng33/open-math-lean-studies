module

public import BudgetAsymptotics.Capacity

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Segment
open Filter SecondTerm
open scoped Topology
noncomputable section


theorem grid_window : ∀ᶠ m : ℕ in atTop,
    T m ≤ grid m ∧ T m ^ 4 ≤ 16 * grid m ∧ grid m ≤ m := by
  filter_upwards [budget_window,T_atTop.eventually_ge_atTop 256, eventually_gt_atTop 0,
    (negligible_power 4).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with m hw ht hm hs
  have ht' : 0 ≤ T m := by linarith
  have h₀ := (div_lt_iff₀ (by positivity : (0:ℝ)<m)).mp hs
  obtain ⟨_,hl,h₁,h₂,_⟩ := hw
  obtain ⟨ha,hb⟩ := grid_bounds hl
  have h₃ := pow_le_pow_left₀ ht' h₁ 4
  have h₄ := pow_le_pow_left₀ (one_pos.trans_le hl).le h₂ 4
  have h₅ := mul_le_mul_of_nonneg_right (show 16 ≤ T m ^ 3 by
    nlinarith [le_self_pow₀ (show 1 ≤ T m by linarith) (show 3 ≠ 0 by decide)]) ht'
  exact ⟨by linarith,by linarith,by linarith⟩

theorem layer_window : ∀ᶠ m : ℕ in atTop,
    tail m + 8 ≤ depth m ∧ (depth m:ℝ) - 6 ≤ 2*T m := by
  have hv := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp T_atTop
  have hv' : Tendsto (fun m => V m / T m) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,one_mul,add_zero,V] using hv
  filter_upwards [base_large,budget_window,T_atTop.eventually_ge_atTop 256,
    eventually_gt_atTop 0,
    hv'.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num))] with m hm hw ht hp hv
  obtain ⟨_,hl,_,h₀,_,h₁,h₂⟩ := hw
  have h₃ := Real.logb_nonneg (by norm_num : (1:ℝ)<2) hl
  have h₄ : Real.logb 2 (level m) ≤ V m :=
    Real.logb_le_logb_of_le (by norm_num) (one_pos.trans_le hl) h₀
  have h₅ : V m < (1/8) * T m := (div_lt_iff₀ (by linarith : 0 < T m)).mp hv
  have h₆ : (tail m:ℝ) < 4 * Real.logb 2 (level m)+1 := by
    rw [tail,Real.logb_pow]
    push_cast
    exact Nat.ceil_lt_add_one (by positivity)
  have hr := depth_identity hp (one_pos.trans_le hl)
  obtain ⟨ha,hb⟩ := phase_log_bounds hm
  have lt : (tail m:ℝ)+8 ≤ depth m := by linarith
  exact ⟨by exact_mod_cast lt,by linarith⟩

/-- Uniform bounds used to estimate the final row and tail lengths. -/
structure Room (m : ℕ) (i : Fin 8) : Prop where
  phase_large : 1 ≤ base m
  selected : active m i
  positive : 0 < m
  big : 256 ≤ T m
  depth_lower : tail m + 8 ≤ depth m
  depth_upper : (depth m:ℝ) - 6 ≤ 2*T m
  grid_large : T m ≤ grid m
  grid_fourth : T m ^ 4 ≤ 16 * grid m
  grid_small : grid m ≤ m
  size_large : 256 ≤ size m
  width_pos : 0 < A m i
  chain_cost : U m i + A m i ≤ m
  cap_square : capacity m i ≤ m ^ 2
  degree_bound : B m i < m ^ 2

theorem room_eventually : ∀ᶠ m : ℕ in atTop, ∀ i, active m i → Room m i := by
  filter_upwards [base_large,budget_window,T_atTop.eventually_ge_atTop 256, eventually_gt_atTop 0,
    size_atTop.eventually_ge_atTop 256, layer_window,grid_window,unit_bounds, cost_window,
    width_window] with m hm hw ht hp hs hd hg hu hc ha
  intro i hi
  have hd' : 6 ≤ depth m := by omega
  have he := (hc i hi).1.trans (sub_le_self _ (show 0 ≤ levelCost m by
    unfold levelCost rootLevel; positivity))
  obtain ⟨h₁,h₂,_⟩ := ha i hi
  have ha' : (0:ℝ) < A m i := by rwa [A_cast]
  have h₃ : (U m i:ℝ) + A m i ≤ m := by
    rw [U_cast i hd',A_cast,chainBudget]
    linarith
  have h₄ := mul_le_mul_of_nonneg_left (hu i hi).1 h₁.le
  have h₅ : width m i * level m ≤ 2 * m := by
    linarith [mul_le_mul_of_nonneg_left hw.2.2.2.1 h₁.le]
  have h₆ := cap_upper hm hi hd'
  have h₇ : 1 ≤ inflation m := by unfold inflation rootLevel; exact le_add_of_nonneg_right (by positivity)
  have h₈ : (capacity m i:ℝ) ≤ (m:ℝ)^2 := by
    linarith only [h₆,mul_le_mul_of_nonneg_right h₅ (show (0:ℝ) ≤ m by positivity),
      mul_le_mul_of_nonneg_left h₇ (show 0 ≤ (capacity m i:ℝ) by positivity)]
  rw [← B_cast hm hi hd'] at h₂
  exact ⟨hm,hi,hp,ht,hd.1,hd.2,hg.1,hg.2.1,hg.2.2,hs,by exact_mod_cast ha',
    by exact_mod_cast h₃,by exact_mod_cast h₈,by exact_mod_cast h₂⟩

end
end MultiplicationBudget.BudgetAsymptotics.Segment
