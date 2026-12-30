module

public import LogRank.DoubleWeightBase

/-! The retained coefficient of one band pays the full factorial. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.DoubleMark

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {s k d : ℕ}

theorem rate_dom (hd : 1 ≤ d) (hk : k ≤ d) : (k:ℝ) ≤ rate d := by
  have he : (1:ℝ) ≤ d := by exact_mod_cast hd
  unfold rate
  apply (Nat.cast_le.mpr hk).trans
  have hc : (d:ℝ) + 1 ≤ ((d:ℝ) + 1)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀
      (by linarith : (1:ℝ) ≤ (d:ℝ) + 1) (by decide : 1 ≤ 3)
  linarith only [he,hc]

theorem band_lower (hd : 1 ≤ d) (hs : s ≤ k) (hk : k ≤ d) (H : Op Z d) (f : Coef Z d) :
    (k.factorial:ℝ)^2 * en (read H f s) ≤ en (liftT (rate d) H f k) := by
  let t (j : ℕ) := rate d ^ j * ((k-j).factorial:ℝ)
  have he : (k.descFactorial s:ℝ) ≤ (k:ℝ)^s := by
    exact_mod_cast Nat.descFactorial_le_pow k s
  have ht : (k.factorial:ℝ) ≤ t s := by
    have hf : ((k-s).factorial:ℝ) * k.descFactorial s = k.factorial := by
      exact_mod_cast Nat.factorial_mul_descFactorial hs
    rw [← hf,mul_comm]
    exact mul_le_mul_of_nonneg_right
      (he.trans (pow_le_pow_left₀ (by positivity) (rate_dom hd hk) _)) (by positivity)
  have hc : (1:ℝ) ≤ k.choose s := by exact_mod_cast Nat.choose_pos hs
  change _ ≤ en (band t H f k)
  rw [band_en]
  refine le_trans ?_ (single_le_sum (f := fun j => (k.choose j:ℝ) * (t j ^ 2 * en (read H f j)))
    (fun j _ => mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (en_nn _)))
    (mem_range.mpr (Nat.lt_succ_of_le hs)))
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2)
    (en_nn _)).trans (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (en_nn _)) hc)

theorem energy_ge (hd : 1 ≤ d) (hs : s ≤ k) (hk : k+k=d) (H : Op Z d) (f : Coef Z d) :
    (k.factorial:ℝ)^6 * en (read H f s)^2 ≤ energy (rate d) H f k d := by
  let U := liftT (rate d) H f k
  have hkd : k ≤ d := by omega
  have h : (k.factorial:ℝ)^3 * en (read H f s) ≤ sqMean d (poly U) := by
    rw [poly_pair hkd U (liftT_inv _ _ _ _),pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left (band_lower hd hs hkd H f) (by positivity)
  have hu := pow_le_pow_left₀ (mul_nonneg (by positivity) (en_nn _)) h 2
  rw [mul_pow,← pow_mul] at hu
  exact hu.trans (sqMean_fourth (poly U))

theorem allowance_le (hd : 1 ≤ d) (hk : k+k=d) :
    allowance d ≤ (2:ℝ)^(103*d)*(k.factorial:ℝ)^6 := by
  have hu : (d.factorial:ℝ) ≤ 2^d * (k.factorial:ℝ)^2 := by
    have hx : (d.choose k:ℝ) * k.factorial * k.factorial = d.factorial := by
      rw [← hk]
      exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial k k
    rw [← hx,mul_assoc,sq]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.choose_le_two_pow d k) (by positivity)
  have hpos : (1:ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_le hd
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hpos) hu 3)
    (by positivity : (0 : ℝ) ≤ 2^(100*d))).trans_eq
  rw [mul_pow,← pow_mul,← pow_mul,← mul_assoc,← pow_add,
    show 100*d+d*3 = 103*d by omega]

end LogRank.Square.Fast.DoubleMark
