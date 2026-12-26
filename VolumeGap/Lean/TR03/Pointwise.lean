module

public import TR03.DualReverse
public import TR03.ReversePrecision
public import TR03.Universal
import Mathlib.Tactic.Linarith

/-! A dimension-by-dimension comparison to the balanced model. The
upper and lower comparisons are both available before taking suprema. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
variable {r n k : ℕ}

/-- Starting at a prescribed positive balanced spectrum, construct a
positive spectrum at the requested dimensions. -/
theorem from_balanced (hk : 2 ≤ k) (hn : k+2 ≤ n) (hr : min k (n-k) = r)
    {l : Fin (2*r) → ℝ} (hl : Positive l) :
    ∃ w : Fin n → ℝ, Positive w ∧ y r l / x r l ≤ 672 * (y k w / x k w) := by
  rcases le_total k (n-k) with h|h
  · rw [min_eq_left h] at hr
    subst r
    exact reverse_covariance_spectrum (by omega) (by omega) hl (by norm_num)
  rw [min_eq_right h] at hr
  exact reverse_precision_spectrum (by omega) (by omega) (by omega) hl

/-- For every individual pair with smaller dimension r, the joint gap
is within universal factors of the balanced gap with parameter r. -/
theorem pointwise_comparison (hk : 2 ≤ k) (hn : k+2 ≤ n) (hr : min k (n-k) = r) :
    R (2*r) r / 672 ≤ R n k ∧ R n k ≤ (260/3:ℝ) * R (2*r) r := by
  refine ⟨?_,balanced_reduction hk hn hr⟩
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 672),mul_comm (R n k)]
  rcases le_total k (n-k) with h|h
  · rw [min_eq_left h] at hr
    subst r
    refine (reverse_covariance (r := k) (n := n) (by omega) (by omega)).trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num)
      (zero_le_one.trans (R_basic (by omega : k<n)).1)
  rw [min_eq_right h] at hr
  exact reverse_precision (by omega) (by omega) (by omega)

theorem growth_lower_transfer {F : ℕ → ℝ}
    (h : ∀ j : ℕ, 2 ≤ j → F j ≤ R (2*j) j) (hk : 2 ≤ k) (hn : k+2 ≤ n) :
    F (min k (n-k)) / 672 ≤ R n k :=
  (div_le_div_of_nonneg_right (h _ (by omega)) (by norm_num)).trans
    (pointwise_comparison hk hn rfl).1

end TR03
