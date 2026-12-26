module

public import BudgetAsymptotics.Degree

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Segment
open Filter SecondTerm
open scoped Topology
noncomputable section


open Asymptotics

theorem term_window :
    ∀ᶠ m : ℕ in atTop, 612/1000 ≤ term m ∧ term m ≤ 5 := by
  filter_upwards [signal_bounds,
    term_sub_signal_zero.eventually (lt_mem_nhds (show (-1:ℝ)/1000 < 0 by norm_num)),
    term_sub_signal_zero.eventually (gt_mem_nhds zero_lt_one)] with m hs hl hu
  change -1/1000 < term m - signal m at hl
  change term m - signal m < 1 at hu
  exact ⟨by linarith [hs.1],by linarith [hs.2]⟩

/-- The full integer length R of SEGMENT-TRANSFER, with the two ceiling terms. -/
theorem degree_liminf_strong : 613/1000 ≤ liminf term atTop := by
  have hup := isBoundedUnder_of_eventually_le (term_window.mono fun _ h => h.2)
  refine le_of_forall_lt_imp_le_of_dense fun x hx => le_liminf_of_le hup.isCoboundedUnder_ge ?_
  have h : x - 613/1000 < 0 := sub_neg.mpr hx
  filter_upwards [signal_bounds,term_sub_signal_zero.eventually (lt_mem_nhds h)] with m hs hu
  change x - 613/1000 < term m - signal m at hu
  linarith [hs.1]

theorem degree_liminf : 61/100 < liminf
    (fun m : ℕ => (m:ℝ)^2 / ((m:ℝ)^2 - degree m) - T m - V m) atTop := by
  simp_rw [sub_sub]
  exact lt_of_lt_of_le (by norm_num) degree_liminf_strong

theorem degree_deficit : ∀ᶠ m : ℕ in atTop,
    0 < (m:ℝ)^2 - degree m ∧
    (m:ℝ)^2 / (T m+V m+5) ≤ (m:ℝ)^2 - degree m ∧
    (m:ℝ)^2 - degree m ≤ (m:ℝ)^2 / (T m+V m+612/1000) := by
  filter_upwards [term_window,term_estimate,budget_window] with m hw he hb
  have hp := hb.1
  have hv : 0 ≤ V m := Real.logb_nonneg (by norm_num) (by linarith)
  have hd : 0 < (m:ℝ)^2 - degree m := sub_pos.mpr (by exact_mod_cast he.1)
  rw [term] at hw
  refine ⟨hd,(div_le_iff₀ (by linarith)).mpr ?_, (le_div_iff₀ (by linarith)).mpr ?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hd).mp (by linarith [hw.2])
  · rw [mul_comm]
    exact (le_div_iff₀ hd).mp (by linarith [hw.1])

theorem leading_bounds : ∀ᶠ m : ℕ in atTop,
    0 ≤ leading m - ((m:ℝ)^2 - degree m) ∧
    leading m - ((m:ℝ)^2 - degree m) ≤ 5*scale m := by
  filter_upwards [degree_deficit,budget_window] with m hd hb
  have hp := hb.1
  have ht : 0 < T m := by linarith
  have hv : 0 ≤ V m := Real.logb_nonneg (by norm_num) (by linarith)
  have hz : 0 < T m + V m := by linarith
  have hy : 0 < T m + V m + 5 := by linarith
  refine ⟨sub_nonneg.mpr (hd.2.2.trans (div_le_div_of_nonneg_left (by positivity) hz (by linarith))),?_⟩
  calc
    _ ≤ leading m - (m:ℝ)^2/(T m + V m + 5) := sub_le_sub_left hd.2.1 _
    _ = 5*((m:ℝ)^2/((T m + V m)*(T m + V m + 5))) := by unfold leading; field_simp; ring
    _ ≤ 5*scale m := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [sq]
      exact mul_le_mul (by linarith) (by linarith) ht.le hz.le

theorem fractional :
    (fun m : ℕ => ((m:ℝ)^2 - degree m) - leading m) =O[atTop] scale := by
  apply isBigO_iff.mpr
  refine ⟨5, ?_⟩
  filter_upwards [leading_bounds] with m h
  have hs : 0 ≤ scale m := by unfold scale; positivity
  rw [Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg h.1,Real.norm_eq_abs,abs_of_nonneg hs]
  exact h.2

/-- The expansion for the numerical degree of this schedule, before
identifying any program that realizes it. -/
theorem two_term :
    (fun m : ℕ => ((m:ℝ)^2 - degree m) - expansion m) =O[atTop] scale := by
  simpa only [sub_add_sub_cancel] using fractional.add truncation_error

end
end MultiplicationBudget.BudgetAsymptotics.Segment
