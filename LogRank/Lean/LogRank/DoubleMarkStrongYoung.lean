module

public import LogRank.DoubleMarkInverse

/-! Weighted two-term estimates for successively closing the filter tail,
the sum over positive shared orders, and the energy at the peak. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.DoubleMark.Strong

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I : Type} [Fintype I] {N : ℕ} {p : ℝ}

/-- Young's inequality, with the factor on the first summand close to one. -/
theorem young (hp : 0 ≤ p) (F G : (I → ℂ) → ℂ) :
    p * sqMean N (F+G) ≤ (p+1)*sqMean N F + p*(p+1)*sqMean N G := by
  simp only [sqMean,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [Pi.add_apply,mul_left_comm p (prob x),mul_left_comm (p+1) (prob x),
    mul_left_comm (p*(p+1)) (prob x),← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (prob_nn x)
  simp only [Complex.normSq_eq_norm_sq]
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) hp).trans
  linarith only [sq_nonneg (‖F (coord x)‖ - p*‖G (coord x)‖)]

theorem young_sub (hp : 0 ≤ p) (F G : (I → ℂ) → ℂ) :
    p * sqMean N (F-G) ≤ (p+1)*sqMean N G + p*(p+1)*sqMean N F := by
  have he : sqMean N (-G) = sqMean N G := by
    simp only [sqMean,Pi.neg_apply,Complex.normSq_eq_norm_sq,norm_neg]
  have h := young (N := N) hp (-G) F
  rwa [he,add_comm (-G),← sub_eq_add_neg] at h

end LogRank.Square.Fast.DoubleMark.Strong
