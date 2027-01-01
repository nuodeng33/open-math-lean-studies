module

public import LogRank.TaperFlowFiber

/-! Numerical reserve for a single tail test on a restricted set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TaperFlow

open Finset Matrix Moment Real PaneFlow
open scoped Classical

variable {Y : Type} {K : ℕ} {U V : Finset Y}

set_option exponentiation.threshold 70000

theorem k_four (hK : 10^10 ≤ K) : 4 ≤ (K:ℝ) := by
  exact_mod_cast (show (4:ℕ) ≤ K by omega)

theorem fee_bound {k : ℝ} (hk : 4 ≤ k) : 4 * k^12000 ≤ k^13000 := by
  have hp : 1 ≤ k := by linarith
  apply le_trans (mul_le_mul_of_nonneg_right hk (pow_nonneg (zero_le_one.trans hp) 12000))
  rw [← pow_succ']
  exact pow_le_pow_right₀ hp (by decide)

private theorem exp_margin {k : ℝ} (hk : 4 ≤ k) :
    exp (k^50000) * exp (-(k^60000)) ≤ 1 / (4 * k^12000) := by
  have hp : 1 ≤ k := by linarith
  have ha := (fee_bound hk).trans (pow_le_pow_right₀ hp
    (show (13000:ℕ) ≤ 50000 by decide))
  have hb : 2 * k^50000 ≤ k^60000 := by
    apply le_trans (mul_le_mul_of_nonneg_right (show 2 ≤ k by linarith)
      (pow_nonneg (zero_le_one.trans hp) 50000))
    rw [← pow_succ']
    exact pow_le_pow_right₀ hp (by decide)
  have hc : 0 < k := by linarith
  rw [← exp_add,le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (4 * k^12000))) (exp_pos _).le)
  rw [← exp_add,exp_le_one_iff]
  linarith only [ha,hb]

theorem restricted_charge (hK : 10^10 ≤ K) (hs : V ⊆ U) (hv : V.Nonempty)
    (hl : log ((U.card:ℝ)/V.card) ≤ (K:ℝ)^50000) :
    (U.card:ℝ) * exp (-(K:ℝ)^60000) ≤ (V.card:ℝ) / (4 * (K:ℝ)^12000) := by
  have hh := (log_le_iff_le_exp (div_pos (card_real (hv.mono hs)) (card_real hv))).mp hl
  have h := (div_le_iff₀ (card_real hv)).mp hh
  apply le_trans (mul_le_mul_of_nonneg_right h (exp_pos _).le)
  rw [mul_comm (exp _),mul_assoc]
  simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left (exp_margin (k_four hK)) (card_real hv).le

theorem floor_margin {k u : ℝ} (hk : 4 ≤ k) (hu : 1/k^12000 < u) :
    1/k^64000 ≤ u/k^4 := by
  have hp : 1 ≤ k := by linarith
  have ht : 0 < k := by linarith
  apply le_trans _ (div_le_div_of_nonneg_right hu.le (by positivity : 0 ≤ k^4))
  rw [← div_mul_eq_div_div,← pow_add]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hp (by decide))

end LogRank.TaperFlow
