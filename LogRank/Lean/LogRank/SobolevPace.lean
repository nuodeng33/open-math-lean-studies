module

public import LogRank.SobolevChange

/-! At quadratic speed the marked-slot estimate has geometric margin in every shared order. -/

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


def pace (d : ℕ) : ℝ := 1048576 * ((d:ℝ)+1)^2

private theorem mixed (hh : h ≤ k) (hk : k ≤ d) :
    mixedCoef (pace d) k h ≤ (k.descFactorial h:ℝ) * ((d:ℝ)+1)^h * pace d ^ h := by
  have he : ((k-h).factorial:ℝ) * k.descFactorial h = k.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hh
  have hu : (k.descFactorial h:ℝ) ≤ ((d:ℝ)+1)^h :=
    (show (k.descFactorial h:ℝ) ≤ (k:ℝ)^h by exact_mod_cast Nat.descFactorial_le_pow k h).trans
      (pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr hk).trans
        (le_add_of_nonneg_right zero_le_one)) h)
  have hr : 0 < pace d := by unfold pace; positivity
  have ht : mixedCoef (pace d) k h ≤ (k.descFactorial h:ℝ)^2 * pace d ^ h := by
    rw [mixedCoef,← he,div_le_iff₀ (by positivity),mul_pow]
    have ha : (1:ℝ) ≤ h.factorial := by exact_mod_cast Nat.factorial_pos h
    exact (le_mul_of_one_le_right (by positivity) ha).trans_eq (by ring)
  apply ht.trans
  rw [sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity)

private theorem scalar (d : ℕ) (hp : 1 ≤ h) :
    (16777216:ℝ)^h * ((((d:ℝ)+1)^h)^2 * (d:ℝ)^(h+h) * (2 * 32^(h+1))) ≤
      (pace d ^ h)^2 := by
  let D := (d:ℝ)+1
  have hd : 1 ≤ D := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hL : (d:ℝ)^(h+h) ≤ (D^2)^h := by
    rw [← pow_mul,two_mul]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _
  have hR : 2*(32:ℝ)^(h+1) ≤ (2*32^2)^h := by
    rw [mul_pow (2:ℝ) _ h,← pow_mul]
    exact mul_le_mul (le_self_pow₀ (by norm_num) (by omega))
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
  have hprice : 16777216 * (D^2 * D^2 * (2*32^2)) ≤ (pace d)^2 := by
    change _ ≤ (1048576*D^2)^2
    linarith only [show 0 ≤ D^4 by positivity]
  have heq : (D^h)^2 = (D^2)^h := by rw [← pow_mul,← pow_mul,Nat.mul_comm h 2]
  change (16777216:ℝ)^h * ((D^h)^2 * _ * _) ≤ _
  rw [heq]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left hL (by positivity)) hR
      (by positivity) (by positivity)) (by positivity : (0:ℝ) ≤ 16777216^h)).trans
  rw [← mul_pow,← mul_pow,← mul_pow,← pow_mul,Nat.mul_comm h 2,pow_mul]
  exact pow_le_pow_left₀ (by positivity) hprice h

theorem mixed_price (hp : 1 ≤ h) (hh : h ≤ k) (hk : k ≤ d) :
    (16777216:ℝ)^h * ((mixedCoef (pace d) k h)^2 * (d:ℝ)^(h+h) *
      (2 * 32^(h+1))) ≤ (k.descFactorial h:ℝ)^2 * (pace d ^ h)^4 := by
  have hr : 0 < pace d := by unfold pace; positivity
  have hm : 0 ≤ mixedCoef (pace d) k h := by unfold mixedCoef; positivity
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hm (mixed hh hk) 2) (by positivity)) (by positivity))
    (by positivity : (0:ℝ) ≤ 16777216^h)).trans
  have hs := mul_le_mul_of_nonneg_left (scalar d hp)
    (show 0 ≤ (k.descFactorial h:ℝ)^2 * (pace d ^ h)^2 by positivity)
  linarith only [hs]

end LogRank.Square.Fast.Sobolev
