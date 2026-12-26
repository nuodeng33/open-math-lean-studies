import SegmentTransfer.Endpoint
import RollingFourier.SecondOrderConverse

/-! Pass from the degree attained by the schedule to the genuine same-degree
real boundary d(m). Positivity and an upper bound on the reciprocal remainder
come from the independently verified reverse estimate. -/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
open Circuit Segment SecondTerm AlgebraicBoundary Filter
open scoped Topology

theorem normalized_liminf_strong : (613 : ℝ) / 1000 ≤ liminf SecondTerm.normalized atTop := by
  have hpos := RollingFourier.chapter5_second_term_unconditional.2.2
  have hge : ∀ᶠ m : ℕ in atTop, Segment.term m ≤ SecondTerm.normalized m := by
    filter_upwards [real_degree_eventually,hpos] with m hm hp
    have hle : (Segment.degree m : ℝ) ≤ d m := by exact_mod_cast hm
    have hden : SecondTerm.deficit m ≤ (m : ℝ)^2 - Segment.degree m :=
      sub_le_sub_left hle _
    exact sub_le_sub (div_le_div_of_nonneg_left (sq_nonneg (m : ℝ)) hp hden) le_rfl
  have hbound := RollingFourier.chapter5_second_term_unconditional.2.1
  obtain ⟨C,hC⟩ := Asymptotics.isBigO_iff.mp hbound
  have hup : ∀ᶠ m : ℕ in atTop, SecondTerm.normalized m ≤ C := by
    filter_upwards [hC] with m hm
    have hhm : |SecondTerm.normalized m| ≤ C := by
      simpa only [Real.norm_eq_abs,abs_one,mul_one] using hm
    exact (le_abs_self _).trans hhm
  refine le_of_forall_lt_imp_le_of_dense fun x hx =>
    le_liminf_of_le (isBoundedUnder_of_eventually_le hup).isCoboundedUnder_ge ?_
  have hlt : x - 613/1000 < 0 := sub_neg.mpr hx
  filter_upwards [hge,signal_bounds,term_sub_signal_zero.eventually (lt_mem_nhds hlt)]
    with m ht hs hu
  change x - 613/1000 < Segment.term m - signal m at hu
  linarith only [ht,hs.1,hu]

theorem original_real_limit :
    (61 : ℝ) / 100 < liminf (fun m : ℕ =>
      (m : ℝ)^2 / ((m : ℝ)^2 - d m) - Real.logb 2 (m : ℝ) -
        Real.logb 2 (Real.logb 2 (m : ℝ))) atTop := by
  simp_rw [sub_sub]
  exact lt_of_lt_of_le (by norm_num) normalized_liminf_strong

#print axioms normalized_liminf_strong
#print axioms original_real_limit

end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
