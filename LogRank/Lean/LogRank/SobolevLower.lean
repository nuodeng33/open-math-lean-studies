module

public import LogRank.SobolevPace
public import LogRank.DoubleWeightLower

/-! Lower bound by a single retained band at quadratic speed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Sobolev

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b ξ ρ : ℝ} {G H P B : Op Z d}

theorem pace_dom (hd : 1 ≤ d) (hk : k ≤ d) : (k:ℝ) ≤ pace d := by
  have he : (1:ℝ) ≤ d := by exact_mod_cast hd
  unfold pace
  apply (Nat.cast_le.mpr hk).trans
  have hc : (d:ℝ) + 1 ≤ ((d:ℝ) + 1)^2 := by
    simpa only [pow_one] using pow_le_pow_right₀
      (by linarith : (1:ℝ) ≤ (d:ℝ) + 1) (by decide : 1 ≤ 2)
  linarith only [he,hc]

theorem band_lower (hd : 1 ≤ d) (hs : s ≤ k) (hk : k ≤ d) (H : Op Z d) (f : Coef Z d) :
    (k.factorial:ℝ)^2 * en (read H f s) ≤ en (liftT (pace d) H f k) := by
  let t (j : ℕ) := pace d ^ j * ((k-j).factorial:ℝ)
  have he : (k.descFactorial s:ℝ) ≤ (k:ℝ)^s := by
    exact_mod_cast Nat.descFactorial_le_pow k s
  have ht : (k.factorial:ℝ) ≤ t s := by
    have hf : ((k-s).factorial:ℝ) * k.descFactorial s = k.factorial := by
      exact_mod_cast Nat.factorial_mul_descFactorial hs
    rw [← hf,mul_comm]
    exact mul_le_mul_of_nonneg_right
      (he.trans (pow_le_pow_left₀ (by positivity) (pace_dom hd hk) _)) (by positivity)
  have hc : (1:ℝ) ≤ k.choose s := by exact_mod_cast Nat.choose_pos hs
  change _ ≤ en (band t H f k)
  rw [band_en]
  refine le_trans ?_ (single_le_sum (f := fun j => (k.choose j:ℝ) * (t j ^ 2 * en (read H f j)))
    (fun j _ => mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (en_nn _)))
    (mem_range.mpr (Nat.lt_succ_of_le hs)))
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2)
    (en_nn _)).trans (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (en_nn _)) hc)

theorem energy_ge (hd : 1 ≤ d) (hs : s ≤ k) (hk : k+k=d) (H : Op Z d) (f : Coef Z d) :
    (k.factorial:ℝ)^6 * en (read H f s)^2 ≤ energy (pace d) H f k d := by
  let U := liftT (pace d) H f k
  have hkd : k ≤ d := by omega
  have h : (k.factorial:ℝ)^3 * en (read H f s) ≤ sqMean d (poly U) := by
    rw [poly_pair hkd U (liftT_inv _ _ _ _),pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left (band_lower hd hs hkd H f) (by positivity)
  have hu := pow_le_pow_left₀ (mul_nonneg (by positivity) (en_nn _)) h 2
  rw [mul_pow,← pow_mul] at hu
  exact hu.trans (sqMean_fourth (poly U))

end LogRank.Square.Fast.Sobolev
