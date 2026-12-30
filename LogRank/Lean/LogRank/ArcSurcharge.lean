module

public import LogRank.ArcRay
public import LogRank.ArcTaylorSeries

/-! Payment for adding two marked slots with a single Taylor coefficient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s n m j N : ℕ}
    {f v : Coef Z d} {t r δ η X A ρ : ℝ} {G H J P : Op Z d} {B : Bi Z d}


private theorem top_price (hr : 0 ≤ r) (hs : s ≤ d) (n : ℕ) :
    theta r s n * n.factorial ≤ ((d:ℝ)^2*r)^n := by
  have ht (l : ℕ) (hl : l ≤ d) : (l.descFactorial n:ℝ) ≤ (d:ℝ)^n := by
    exact_mod_cast (Nat.descFactorial_le_pow l n).trans (Nat.pow_le_pow_left hl _)
  have hi := ht s hs
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at hi
  have hf := ht (s-n) (by omega)
  rw [theta,mul_pow,sq,mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul hi hf (by positivity) (by positivity)) (pow_nonneg hr n))
  exact le_of_eq (by ring)

private theorem next_inv (hp : 1 ≤ h) (hd : h+2*n ≤ d) :
    (d:ℝ)^(4*n)*(16/nextGain d h n)^(4*n) =
      (16:ℝ)^(4*n)* ((d:ℝ)^2)^n * ((h:ℝ)+2*n)^(2*n) := by
  have hz : 0 < nextGain d h n := zero_lt_one.trans_le (gain_one hp hd)
  have hu := gain_sq hp n d
  push_cast at hu
  have he : (d:ℝ)*(16/nextGain d h n) = 16*(nextGain d h n)*((h:ℝ)+2*n) := by
    nth_rw 1 [← hu]
    field_simp
  rw [← mul_pow,he,pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow]
  congr 1
  nth_rw 1 [← hu]
  ring

set_option maxHeartbeats 600000 in
theorem taylor_budget (hp : 1 ≤ h) (hd : h+2*n ≤ d) (hs : s ≤ d)
    (hr : 0 ≤ r) (hr' : (2:ℝ)^64*(d:ℝ)^3 ≤ r^2) :
    16^n * (theta r s n)^4 * (d:ℝ)^(4*n) *
      (2^(8*n) * (16/nextGain d h n)^(4*n)) * 65536^(h+2*n) ≤
      (2:ℝ)^(32*h)*((d:ℝ)^2*r^4)^(2*n) := by
  have hw : (2:ℝ)^76*(d:ℝ)^6 ≤ r^4 := by
    apply le_trans _ (show (2^64*(d:ℝ)^3)^2 ≤ r^4 from by
      rw [show (4:ℕ)=2*2 by decide,pow_mul]
      exact pow_le_pow_left₀ (by positivity) hr' 2)
    rw [mul_pow,← pow_mul,← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide)) (by positivity)
  have hz : 0 < (n.factorial:ℝ) := by positivity
  apply le_of_mul_le_mul_right _ (pow_pos hz 4)
  rw [show 16^n * (theta r s n)^4 * (d:ℝ)^(4*n) *
      (2^(8*n) * (16/nextGain d h n)^(4*n)) * 65536^(h+2*n) * (n.factorial:ℝ)^4 =
      16^n * (theta r s n * n.factorial)^4 * 2^(8*n) *
      ((d:ℝ)^(4*n)*(16/nextGain d h n)^(4*n)) * 65536^(h+2*n) by ring,
      next_inv hp hd]
  have hθ : 0 ≤ theta r s n := by unfold theta; positivity
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (top_price hr hs n) 4) (by positivity)) (by positivity))
      (mul_le_mul_of_nonneg_left (price_add h n) (by positivity))
      (by positivity) (by positivity)) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show ((d:ℝ)^4*r^4*((2:ℝ)^76*d^6))^n ≤ ((d:ℝ)^2*r^4)^(2*n) from by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (d:ℝ)^4*r^4)).trans_eq (by ring)) n)
      (by positivity)) (by positivity))
  rw [show (65536:ℝ)=2^16 by norm_num,show (16:ℝ)=2^4 by norm_num]
  simp only [mul_pow,← pow_mul,pow_add]
  exact le_of_eq (by ring)

end LogRank.Square.Fast.Arc
