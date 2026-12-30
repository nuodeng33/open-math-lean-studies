module

public import LogRank.BrookReadBounds
public import LogRank.BrookObservable

/-! Exponential readings and their tensor tests, with no moving coordinates assumed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Compression
open scoped Classical

variable {I : Type} [Fintype I] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k n : ℕ} {F : FieldOf I} {r A C X : ℝ} {x : I → R} {L : R →ₗ[ℝ] ℝ}

theorem showAt_tensor_energy (d : ℕ) (L : R →ₗ[ℝ] ℝ) (x : I → R) (r : ℝ) :
    sqMean d (showAt d L (r • x) 1) = ∑ n ∈ range (d+1),
      (r^(2*n) / (n.factorial:ℝ)) * en (tensorRead L x n) :=
  tensorRead_sqMean (showAt_within ..) (showAt_real_scale d L x r)

theorem showAt_tensor_upper (hc : 0 ≤ C) (hr : r^2 ≤ C*d*A^2)
    (hx : ∀ n ≤ d, A^(2*n) * en (tensorRead L x n) ≤ X) :
    sqMean d (showAt d L (r • x) 1) ≤ (4*C+1)^d * X :=
  tensorRead_upper_all (showAt_within ..) (showAt_real_scale d L x r) hc hr hx

theorem showAt_tensor_lower (hr : (d:ℝ)*A^2 ≤ r^2) (L : R →ₗ[ℝ] ℝ) (x : I → R)
    (n : ℕ) (hn : n ≤ d) :
    A^(2*n) * en (tensorRead L x n) ≤ sqMean d (showAt d L (r • x) 1) :=
  tensorRead_lower (showAt_within ..) (showAt_real_scale d L x r) hr n hn

theorem showAt_tensor_square (hr : (d:ℝ)*A^2 ≤ r^2) (L : R →ₗ[ℝ] ℝ) (x : I → R)
    (n : ℕ) (hn : n ≤ d) :
    (A^(2*n) * en (tensorRead L x n))^2 ≤
      sqMean d (showAt d L (r • x) 1 * showAt d L (r • x) 1) :=
  (pow_le_pow_left₀ (mul_nonneg (by rw [pow_mul]; positivity) (en_nn _))
    (showAt_tensor_lower hr L x n hn) 2).trans (sqMean_square d _)

theorem showAt_tensor_upper_weight {q : ℝ} (hc : 0 ≤ C) (hr : r^2 ≤ C*d*A^2)
    (hq : 0 < q) (hx : ∀ n ≤ d, A^(2*n) * en (tensorRead L x n) ≤ X / q) :
    q * sqMean d (showAt d L (r • x) 1) ≤ (4*C+1)^d * X := by
  apply (mul_le_mul_of_nonneg_left (showAt_tensor_upper hc hr hx) hq.le).trans_eq
  rw [mul_left_comm,mul_div_cancel₀ _ hq.ne']

end LogRank.Square.Fast.Brook
