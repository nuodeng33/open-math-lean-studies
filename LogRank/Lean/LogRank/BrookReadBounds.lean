module

public import LogRank.BrookReadPoly
public import LogRank.ArcMarkRates
public import LogRank.RamseyCount
public import LogRank.FastInvAverage

/-! Converting the exponential energy to the uniform price of all tensor readings. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Compression
open scoped Classical

variable {I : Type} [Fintype I] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k n : ℕ} {F : FieldOf I} {r A C X : ℝ} {x : I → R} {L : R →ₗ[ℝ] ℝ}

theorem sqMean_square (d : ℕ) (F : FieldOf I) : sqMean d F ^ 2 ≤ sqMean d (F*F) :=
  sqMean_fourth (N := d) F

private theorem fac_lower (hr : (d:ℝ)*A^2 ≤ r^2) (hn : n ≤ d) :
    A^(2*n) ≤ r^(2*n) / (n.factorial:ℝ) := by
  have h : (n.factorial:ℝ) ≤ (d:ℝ)^n := by
    exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left hn n)
  rw [le_div_iff₀ (by positivity),pow_mul,pow_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (A^2)^n)).trans
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hr n)

private theorem fac_upper (hc : 0 ≤ C) (hr : r^2 ≤ C*d*A^2) (hn : n ≤ d) :
    r^(2*n) / (n.factorial:ℝ) ≤ ((4*C)^n * (d.choose n:ℝ)) * A^(2*n) := by
  have hf : (n:ℝ)^n ≤ (4:ℝ)^n * n.factorial := by
    exact_mod_cast FourTree.factorial_price n
  have hh := (Arc.choose_scaled hn).trans (mul_le_mul_of_nonneg_right hf (by positivity))
  rw [div_le_iff₀ (by positivity),pow_mul,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg r) hr n).trans
  rw [mul_pow,mul_pow]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (pow_nonneg hc n))
    (by positivity : 0 ≤ (A^2)^n)).trans_eq
  rw [mul_pow]
  ring

theorem tensorRead_lower (hf : Within k F)
    (he : ∀ g : I → ℝ, F (fun i => (g i:ℂ)) =
      (L (shortExp d (∑ i, (r*g i) • x i)) : ℂ))
    (hr : (d:ℝ)*A^2 ≤ r^2) (n : ℕ) (hn : n ≤ d) :
    A^(2*n) * en (tensorRead L x n) ≤ sqMean d F := by
  rw [tensorRead_sqMean hf he]
  apply (mul_le_mul_of_nonneg_right (fac_lower hr hn) (en_nn _)).trans
  apply single_le_sum _ (mem_range.mpr (Nat.lt_succ_of_le hn))
  exact fun j _ => mul_nonneg (div_nonneg (by rw [pow_mul]; positivity) (by positivity))
    (en_nn _)

theorem tensorRead_upper_all (hf : Within k F)
    (he : ∀ g : I → ℝ, F (fun i => (g i:ℂ)) =
      (L (shortExp d (∑ i, (r*g i) • x i)) : ℂ))
    (hc : 0 ≤ C) (hr : r^2 ≤ C*d*A^2)
    (hx : ∀ n ≤ d, A^(2*n) * en (tensorRead L x n) ≤ X) :
    sqMean d F ≤ (4*C + 1)^d * X := by
  rw [tensorRead_sqMean hf he,add_pow,Finset.sum_mul]
  refine sum_le_sum fun j hj => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [one_pow,mul_one]
  apply (mul_le_mul_of_nonneg_right (fac_upper hc hr h) (en_nn _)).trans
  rw [mul_assoc ((4*C)^j * _)]
  exact mul_le_mul_of_nonneg_left (hx j h) (by positivity)

theorem tensorRead_upper (hf : Within k F)
    (he : ∀ g : I → ℝ, F (fun i => (g i:ℂ)) =
      (L (shortExp d (∑ i, (r*g i) • x i)) : ℂ))
    (hc : 0 ≤ C) (hr : r^2 ≤ C*d*A^2) (hz : L 1 = 0) (hX : 0 ≤ X)
    (hx : ∀ n, 1 ≤ n → n ≤ d → A^(2*n) * en (tensorRead L x n) ≤ X) :
    sqMean d F ≤ (4*C + 1)^d * X := by
  apply tensorRead_upper_all hf he hc hr
  intro n hn
  cases n with
  | zero => simpa [en_sum,tensorRead,hz] using hX
  | succ n => exact hx _ (by omega) hn

end LogRank.Square.Fast.Brook
