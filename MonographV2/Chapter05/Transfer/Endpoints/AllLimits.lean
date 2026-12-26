import SegmentTransfer.RealLimit
import SegmentTransfer.AnalyticWiring

/-! Lower limits for exact evaluation of all polynomials and for
the stricter version requiring a cap on every raw product. -/
namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
open Circuit Segment SecondTerm AlgebraicBoundary Filter
open scoped Topology
noncomputable section

def scaled (q : ℕ → ℕ) (m : ℕ) : ℝ :=
  (m : ℝ)^2 / ((m : ℝ)^2 - q m) - (T m + V m)

lemma limit_of_sandwich (q : ℕ → ℕ)
    (place : ∀ᶠ m : ℕ in atTop, Segment.degree m ≤ q m ∧ q m ≤ d m) :
    (613 : ℝ) / 1000 ≤ liminf (scaled q) atTop := by
  obtain ⟨_,hb,hp⟩ := RollingFourier.chapter5_second_term_unconditional
  obtain ⟨C,hC⟩ := Asymptotics.isBigO_iff.mp hb
  have bounds : ∀ᶠ m : ℕ in atTop, Segment.term m ≤ scaled q m ∧ scaled q m ≤ C := by
    filter_upwards [place,hC,hp] with m pair hc pos
    have lo : (Segment.degree m : ℝ) ≤ q m := by exact_mod_cast pair.1
    have hi : (q m : ℝ) ≤ d m := by exact_mod_cast pair.2
    have up : SecondTerm.deficit m ≤ (m : ℝ)^2-q m := sub_le_sub_left hi _
    have down : (m : ℝ)^2-q m ≤ (m : ℝ)^2-Segment.degree m := sub_le_sub_left lo _
    have lower : Segment.term m ≤ scaled q m :=
      sub_le_sub (div_le_div_of_nonneg_left (sq_nonneg (m:ℝ)) (pos.trans_le up) down) le_rfl
    have upper : scaled q m ≤ SecondTerm.normalized m :=
      sub_le_sub (div_le_div_of_nonneg_left (sq_nonneg (m:ℝ)) pos up) le_rfl
    have ub : |SecondTerm.normalized m| ≤ C := by
      simpa only [Real.norm_eq_abs,abs_one,mul_one] using hc
    exact ⟨lower,upper.trans ((le_abs_self _).trans ub)⟩
  have bu := isBoundedUnder_of_eventually_le (bounds.mono fun _ h => h.2)
  refine le_of_forall_lt_imp_le_of_dense fun x hx =>
    le_liminf_of_le bu.isCoboundedUnder_ge ?_
  have hlt : x-613/1000<0 := sub_neg.mpr hx
  filter_upwards [bounds,signal_bounds,term_sub_signal_zero.eventually (lt_mem_nhds hlt)]
    with m hm hs he
  change x-613/1000 < Segment.term m-signal m at he
  linarith only [hm.1,hs.1,he]

theorem capped_liminf_strong : (613:ℝ)/1000 ≤ liminf (scaled d_capped) atTop :=
  limit_of_sandwich _ (exact_chain_eventually.mono fun _ h => ⟨h.1,h.2.1.trans h.2.2⟩)

theorem all_liminf_strong : (613:ℝ)/1000 ≤ liminf (scaled d_all) atTop :=
  limit_of_sandwich _ (exact_chain_eventually.mono fun _ h => ⟨h.1.trans h.2.1,h.2.2⟩)

theorem exact_evaluation_limits :
    (∀ᶠ m : ℕ in atTop, AnalyticWiring m) ∧
    (61:ℝ)/100 < liminf (fun m : ℕ =>
      (m:ℝ)^2 / ((m:ℝ)^2-d_capped m) - Real.logb 2 (m:ℝ) -
       Real.logb 2 (Real.logb 2 (m:ℝ))) atTop ∧
    (61:ℝ)/100 < liminf (fun m : ℕ =>
      (m:ℝ)^2 / ((m:ℝ)^2-d_all m) - Real.logb 2 (m:ℝ) -
       Real.logb 2 (Real.logb 2 (m:ℝ))) atTop ∧
    (61:ℝ)/100 < liminf (fun m : ℕ =>
      (m:ℝ)^2 / ((m:ℝ)^2-d m) - Real.logb 2 (m:ℝ) -
       Real.logb 2 (Real.logb 2 (m:ℝ))) atTop := by
  refine ⟨analytic_wiring_eventually,?_,?_,original_real_limit⟩
  · simp_rw [sub_sub]
    exact lt_of_lt_of_le (by norm_num) capped_liminf_strong
  simp_rw [sub_sub]
  exact lt_of_lt_of_le (by norm_num) all_liminf_strong

#print axioms capped_liminf_strong
#print axioms all_liminf_strong
#print axioms exact_evaluation_limits
end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
