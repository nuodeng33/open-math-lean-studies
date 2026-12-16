import ParityChartC7Graph

/-! # The weighted longitudinal norm excludes losing invertibility in C.7.
The small longitudinal-to-plane coupling is measured only after rescaling s. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

theorem base_norm_le_weighted {M : ℝ} (hM : 1 ≤ M) (v : Base) :
    ‖v‖ ≤ wBase M v := by
  unfold wBase
  rw [Prod.norm_def,Real.norm_eq_abs]
  exact max_le_max_right _ (le_mul_of_one_le_left (abs_nonneg _) hM)

theorem norm_base_s_le_weighted {M : ℝ} (hM : 0 < M) (v : Base) :
    |v.1| ≤ wBase M v/M := by
  apply (le_div_iff₀ hM).mpr
  rw [mul_comm]
  exact le_max_left _ _

theorem weighted_diagonal_lower {M lam ε : ℝ} (hM : 0 ≤ M) (hlam : 1 ≤ lam)
    {B : Endo} (v : Base)
    (hS : M*|(B v).1-v.1| ≤ ε*wBase M v)
    (hT : ‖(B v).2-lam • v.2‖ ≤ ε*wBase M v) :
    (1-ε)*wBase M v ≤ wBase M (B v) := by
  have hS₁ : M*|v.1| ≤ wBase M (B v)+ε*wBase M v := by
    have hs : |v.1| ≤ |(B v).1|+|(B v).1-v.1| := by
      have h := abs_add_le ((B v).1) (-((B v).1-v.1))
      simpa only [show (B v).1+(-((B v).1-v.1))=v.1 by ring,abs_neg] using h
    refine (mul_le_mul_of_nonneg_left hs hM).trans ?_
    rw [mul_add]
    exact add_le_add (le_max_left _ _) hS
  have hT₁ : ‖v.2‖ ≤ wBase M (B v)+ε*wBase M v := by
    have hs : ‖lam • v.2‖ ≤ ‖(B v).2‖+‖(B v).2-lam • v.2‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (B v).2 ((B v).2-lam • v.2)
    have hl : 0 ≤ lam := zero_le_one.trans hlam
    have hh : ‖v.2‖ ≤ ‖lam • v.2‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hl]
      exact le_mul_of_one_le_left (norm_nonneg _) hlam
    exact (hh.trans hs).trans (add_le_add (le_max_right _ _) hT)
  have h : wBase M v ≤ wBase M (B v)+ε*wBase M v := max_le hS₁ hT₁
  linarith

#print axioms weighted_diagonal_lower


end MAIS.CoinLine.ParityChart
