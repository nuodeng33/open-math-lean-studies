module

public import LogRank.FastInvPrefix
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {h k : ℕ}

theorem choose_scaled (hh : h ≤ k) : (k:ℝ)^h ≤ (h:ℝ)^h * (k.choose h:ℝ) := by
  have haux (j : ℕ) (hj : j ≤ h) :
      (k:ℝ)^j * h.descFactorial j ≤ (h:ℝ)^j * k.descFactorial j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j ≤ h := by omega
      have hjk : j ≤ k := by omega
      have hks : (k:ℝ) * ((h:ℝ)-j) ≤ (h:ℝ) * ((k:ℝ)-j) := by
        nlinarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh : (h:ℝ) ≤ k)
          (Nat.cast_nonneg (α := ℝ) j)]
      rw [pow_succ',pow_succ',Nat.descFactorial_succ,Nat.descFactorial_succ,
        Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hj',Nat.cast_sub hjk,
        mul_mul_mul_comm,mul_mul_mul_comm (h:ℝ)]
      exact mul_le_mul hks (ih hj') (by positivity)
        (mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr hjk)))
  have ht := haux h le_rfl
  rw [Nat.descFactorial_self,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
    mul_comm (h.factorial:ℝ),← mul_assoc] at ht
  exact le_of_mul_le_mul_right ht (by exact_mod_cast Nat.factorial_pos h)

theorem retention (hh : h ≤ k) {t : ℝ} (hp : 0 ≤ t) (ht : 2*t ≤ 1)
    (he : (k:ℝ)*(2*t) = h) :
    1 ≤ (6:ℝ)^h * ((k.choose h:ℝ) * (1-t)^(k-h) * t^h) := by
  by_cases hk : k = 0
  · have hz : h = 0 := by omega
    simp [hk,hz]
  have hk' : (0:ℝ) < k := by positivity
  have hc : 1 ≤ (2*t)^h * (k.choose h:ℝ) := by
    apply le_of_mul_le_mul_left _ (pow_pos hk' h)
    rw [← mul_assoc,← mul_pow,he,mul_one]
    exact choose_scaled hh
  have he' : (2*t+1)^k ≤ (3:ℝ)^h := by
    apply (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (2*t)) k).trans
    rw [← Real.exp_natCast_mul,he,
      show (h:ℝ) = h * (1:ℝ) by rw [mul_one],Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hx : 0 ≤ 1-t := by linarith
  have hs : 1 ≤ (3:ℝ)^h * (1-t)^(k-h) := by
    have hu : 1 ≤ (2*t+1)*(1-t) := by nlinarith
    have hm := one_le_pow₀ hu (n := k-h)
    rw [mul_pow] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by linarith : 1 ≤ 2*t+1) (Nat.sub_le k h)).trans he')
      (pow_nonneg hx _))
  refine (one_le_mul_of_one_le_of_one_le hc hs).trans_eq ?_
  rw [mul_pow,show (6:ℝ)^h = 2^h * 3^h by rw [← mul_pow]; norm_num]
  ring

def markRate (a b : ℝ) (k h : ℕ) : ℝ :=
  (k.choose h:ℝ) * (a^2)^(k-h) * (b^2)^h

theorem rate_cost (hh : h ≤ k) {a b : ℝ} (ha : a^2 + b^2 = 1)
    (ht : 2*b^2 ≤ 1) (he : (k:ℝ)*(2*b^2) = h) :
    1 ≤ (64:ℝ)^h * markRate a b k h ^ 2 := by
  have hm := retention hh (sq_nonneg b) ht he
  rw [show 1-b^2 = a^2 by linarith] at hm
  change 1 ≤ (6:ℝ)^h * markRate a b k h at hm
  have hs := one_le_pow₀ hm (n := 2)
  rw [mul_pow,← pow_mul,Nat.mul_comm h 2,pow_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (6:ℝ)^2 ≤ 64) h) (sq_nonneg _))

end LogRank.Square.Fast.Arc
