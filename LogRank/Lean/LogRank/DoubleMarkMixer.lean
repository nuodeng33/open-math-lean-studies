module

public import LogRank.DoubleMark
public import LogRank.DoubleWeightBase

/-! After counting both marked lists, a cubic speed pays the mixing
costs with a geometric margin in the number of shared positions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.DoubleMark

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b : ℝ} {G H P B : Op Z d}

private theorem mixed (hh : h ≤ k) (hk : k ≤ d) :
    mixedCoef (rate d) k h ≤ (k.descFactorial h:ℝ) * ((d:ℝ)+1)^h * rate d ^ h := by
  have he : ((k-h).factorial:ℝ) * k.descFactorial h = k.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hh
  have hu : (k.descFactorial h:ℝ) ≤ ((d:ℝ)+1)^h :=
    (show (k.descFactorial h:ℝ) ≤ (k:ℝ)^h by exact_mod_cast Nat.descFactorial_le_pow k h).trans
      (pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr hk).trans
        (le_add_of_nonneg_right zero_le_one)) h)
  have hr : 0 < rate d := by unfold rate; positivity
  have ht : mixedCoef (rate d) k h ≤ (k.descFactorial h:ℝ)^2 * rate d ^ h := by
    rw [mixedCoef,← he,div_le_iff₀ (by positivity),mul_pow]
    have ha : (1:ℝ) ≤ h.factorial := by exact_mod_cast Nat.factorial_pos h
    exact (le_mul_of_one_le_right (by positivity) ha).trans_eq (by ring)
  apply ht.trans
  rw [sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity)

private theorem scalar (d : ℕ) (hp : 1 ≤ h) :
    (4096:ℝ)^h * ((((d:ℝ)+1)^h)^2 * (d:ℝ)^(h+h) * (2 * (4*((d:ℝ)+1))^(h+1))) ≤
      (rate d ^ h)^2 := by
  let D := (d:ℝ)+1
  have hd : 1 ≤ D := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h₀ : 0 < D := zero_lt_one.trans_le hd
  have hL : (d:ℝ)^(h+h) ≤ (D^2)^h := by
    rw [← pow_mul,two_mul]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _
  have hR : 2*(4*D)^(h+1) ≤ (2*(4*D)^2)^h := by
    rw [mul_pow (2:ℝ) _ h,← pow_mul]
    exact mul_le_mul (le_self_pow₀ (by norm_num) (by omega))
      (pow_le_pow_right₀ (by linarith only [hd]) (by omega)) (by positivity) (by positivity)
  have hprice : 4096 * (D^2 * D^2 * (2*(4*D)^2)) ≤ (rate d)^2 := by
    change _ ≤ (65536*D^3)^2
    linarith only [show 0 ≤ D^6 by positivity]
  have heq : (D^h)^2 = (D^2)^h := by rw [← pow_mul,← pow_mul,Nat.mul_comm h 2]
  change (4096:ℝ)^h * ((D^h)^2 * _ * _) ≤ _
  rw [heq]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left hL (by positivity)) hR
      (by positivity) (by positivity)) (by positivity : (0:ℝ) ≤ 4096^h)).trans
  rw [← mul_pow,← mul_pow,← mul_pow,← pow_mul,Nat.mul_comm h 2,pow_mul]
  exact pow_le_pow_left₀ (by positivity) hprice h

theorem mixed_price (hp : 1 ≤ h) (hh : h ≤ k) (hk : k ≤ d) :
    (4096:ℝ)^h * ((mixedCoef (rate d) k h)^2 * (d:ℝ)^(h+h) *
      (2 * (4*((d:ℝ)+1))^(h+1))) ≤ (k.descFactorial h:ℝ)^2 * (rate d ^ h)^4 := by
  have hr : 0 < rate d := by unfold rate; positivity
  have hm : 0 ≤ mixedCoef (rate d) k h := by unfold mixedCoef; positivity
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hm (mixed hh hk) 2) (by positivity)) (by positivity))
    (by positivity : (0:ℝ) ≤ 4096^h)).trans
  have hs := mul_le_mul_of_nonneg_left (scalar d hp)
    (show 0 ≤ (k.descFactorial h:ℝ)^2 * (rate d ^ h)^2 by positivity)
  linarith only [hs]

end LogRank.Square.Fast.DoubleMark
