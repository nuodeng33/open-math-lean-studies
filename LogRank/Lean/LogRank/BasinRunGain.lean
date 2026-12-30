module

public import LogRank.QuadraticScaleFitBudget
public import LogRank.SlopeParams

/-! One additional power of the base pays for the short inverse. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BasinRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
open Slope
open Precision (Radix)
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K L : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000

open Grade.DoubleMark.Strong (tolerance)

def gain (a : ℕ) : ℕ := max 4 (8*a - if a ≤ 144 then 8 else 9)

theorem gain_pos (a : ℕ) : 4 ≤ gain a := le_max_left _ _

theorem gain_safe (ha₀ : 1 ≤ a) (ha : a ≤ 170) :
    4*gain a+1 ≤ (16*a-4)*4 ∧ (4*gain a+2)*128 ≤ (16*a-6)*255 := by
  unfold gain; split_ifs <;> omega

variable (h : Settings p s B k c)
include h

theorem powers (hd : d+d+1 ≤ B) (ha₀ : 1 ≤ a) (ha : a ≤ 170) :
    (1/(B:ℝ)^(16*a-4))^4 ≤ 1/(B:ℝ)^(4*gain a+1) ∧
    (4^(2*k)*tolerance d (1/(B:ℝ)^(16*a-4)))^255 ≤ (1/(B:ℝ)^(4*gain a+2))^128 := by
  have hb := b_pos h.toParameters.lo
  obtain ⟨h₁,h₂⟩ := gain_safe ha₀ ha
  constructor
  · rw [div_pow,one_pow,← pow_mul]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (b_one h.toParameters.lo) h₁)
  apply (pow_le_pow_left₀ (by unfold Grade.DoubleMark.Strong.tolerance; positivity)
    (QuadraticScale.tolerance_price h hd ha₀) 255).trans
  rw [div_pow,div_pow,one_pow,one_pow,← pow_mul,← pow_mul]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_right₀ (b_one h.toParameters.lo) h₂)

theorem reserve (a : ℕ) :
    (2:ℝ)^(85*(2*k)) * (1/(B:ℝ)^(4*gain a+2)) ≤ 1/(B:ℝ)^(4*gain a+1) := by
  have hb := b_pos h.toParameters.lo
  have hh := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 85*(2*k) ≤ 256*k by omega)).trans h.price
  apply (mul_le_mul_of_nonneg_right hh (by positivity :
    0 ≤ 1/(B:ℝ)^(4*gain a+2))).trans_eq
  rw [pow_succ (B:ℝ) (4*gain a+1)]
  field_simp

theorem price (a : ℕ) :
    (2:ℝ)^(128*(2*k)) * (1/(B:ℝ)^(4*gain a+1)) ≤ (1/((B:ℝ)^gain a)^2)^2 := by
  have hb := b_pos h.toParameters.lo
  rw [show 128*(2*k) = 256*k by omega]
  apply (mul_le_mul_of_nonneg_right h.price (by positivity :
    (0:ℝ) ≤ 1/(B:ℝ)^(4*gain a+1))).trans_eq
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_eq_div_iff (by positivity) (by positivity),
    one_mul,← pow_mul,← pow_mul,← pow_succ',show gain a*(2*2)+1=4*gain a+1 by omega]

theorem unscale (ha₀ : 1 ≤ a) {x : ℝ} (hma : 16*a ≤ m+3) (hx : x ≤ 1/((B:ℝ)^(gain a))^2) :
    ((B:ℝ)^m)^2*x ≤ ((B:ℝ)^(m-(gain a)))^2 := by
  have hp := b_pos h.toParameters.lo
  have hle : gain a ≤ m := by unfold gain; split_ifs <;> omega
  have he : (B:ℝ)^m = (B:ℝ)^(m-(gain a)) * (B:ℝ)^(gain a) := by
    rw [← pow_add,Nat.sub_add_cancel hle]
  apply le_trans (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [he,mul_pow,mul_assoc,mul_one_div,div_self (by positivity),mul_one]

end LogRank.BasinRun
