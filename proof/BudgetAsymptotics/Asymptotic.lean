module

public import BudgetAsymptotics.Signal

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Segment
open Filter SecondTerm
open scoped Topology
noncomputable section

theorem phase_tracking :
    ∀ᶠ m : ℕ in atTop,
      -error m ≤ remainder m - signal m ∧ remainder m - signal m ≤ 196 / T m := by
  filter_upwards [base_large, budget_window, unit_bounds, cost_window, width_window,
    T_atTop.eventually_ge_atTop 28, eventually_gt_atTop 0] with m hm hw hu hc hw' ht hm'
  let i := choice m
  have hi : active m i := (chosen hm).1
  obtain ⟨ha,hb,hc'⟩ := hw' i hi
  obtain ⟨hl,_,hv,hv'⟩ := hu i hi
  have h_l : 7 < units m i := by linarith
  have hcost : 0 ≤ levelCost m := by unfold levelCost rootLevel; positivity
  have h₀ := (hc i hi).1.trans (sub_le_self _ hcost)
  have h₁ : (m:ℝ)^2 / ((m:ℝ)^2-covered m i) ≤
      units m i + (H₀ m i-H₂ m i) + 49 / (units m i-7) := by
    rw [covered_eq] at hb ⊢
    exact reciprocal_upper ha h_l hv' hv h₀ hb
  have h₂ : 49 / (units m i-7) ≤ 196 / T m := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have h₄ := phase_rounded_le hm hi
  have h₅ := depth_identity hm' (lt_of_lt_of_le one_pos hw.2.1)
  have h₆ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (lt_of_lt_of_le one_pos hw.2.1) hw.2.2.2.1
  have h₇ := (fraction_bounds hm hi).2.2.1
  have hs := phase_rounding (table i) (fraction_bounds hm hi).1 (fraction_bounds hm hi).2.1 h₇
  have htotal := (profile_bounds i).2.2.2.1
  have hd := mul_le_mul_of_nonneg_left htotal
    (show 0 ≤ 1 / size m from div_nonneg zero_le_one (size_pos m).le)
  have h₈ : H₂ m i ≤ (table i).shortfall (phase m) + 86 / size m := by
    change H₂ m i ≤ (table i).shortfall (phase m) + 2 * (1 / size m) * (table i).total at hs
    rw [show (86:ℝ)/size m = 86*(1/size m) by ring]
    linarith
  change Real.logb 2 (level m) ≤ V m at h₆
  have hinf := hw.2.2.2.2.2.1
  change -error m ≤ (m:ℝ)^2 / ((m:ℝ)^2-covered m i) - (T m + V m) -
      (1 - Real.logb 2 (phase m) - (table i).shortfall (phase m)) ∧
    (m:ℝ)^2 / ((m:ℝ)^2-covered m i) - (T m + V m) -
      (1 - Real.logb 2 (phase m) - (table i).shortfall (phase m)) ≤ 196 / T m
  have hl' : units m i = (depth m : ℝ)+2-H₀ m i := rfl
  unfold error
  constructor <;> linarith only [h₅,h₆,hinf,hl',h₁,h₂,hc',h₈,h₄]

theorem remainder_sub_signal_zero :
    Tendsto (fun m => remainder m - signal m) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun m => -error m) atTop (𝓝 0) := by simpa using error_zero.neg
  have h₂ := (tendsto_const_nhds (x := (196:ℝ))).div_atTop T_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
    (phase_tracking.mono fun _ h => h.1) (phase_tracking.mono fun _ h => h.2)

theorem remainder_window :
    ∀ᶠ m : ℕ in atTop, 612/1000 ≤ remainder m ∧ remainder m ≤ 5 := by
  filter_upwards [signal_bounds,
    remainder_sub_signal_zero.eventually (lt_mem_nhds (show (-1:ℝ)/1000 < 0 by norm_num)),
    remainder_sub_signal_zero.eventually (gt_mem_nhds zero_lt_one)] with m hs hl hu
  change -1/1000 < remainder m - signal m at hl
  change remainder m - signal m < 1 at hu
  exact ⟨by linarith [hs.1],by linarith [hs.2]⟩

/-- Numerical segment length. This statement does not presuppose that
there exists a circuit attaining the length. -/
theorem length_liminf_strong : 613/1000 ≤ liminf remainder atTop := by
  have hup := isBoundedUnder_of_eventually_le (remainder_window.mono fun _ h => h.2)
  refine le_of_forall_lt_imp_le_of_dense fun x hx => le_liminf_of_le hup.isCoboundedUnder_ge ?_
  have h : x - 613/1000 < 0 := sub_neg.mpr hx
  filter_upwards [signal_bounds,remainder_sub_signal_zero.eventually (lt_mem_nhds h)] with m hs hu
  change x - 613/1000 < remainder m - signal m at hu
  linarith [hs.1]

theorem length_liminf : 61/100 < liminf remainder atTop :=
  lt_of_lt_of_le (by norm_num) length_liminf_strong

end
end MultiplicationBudget.BudgetAsymptotics.Segment
