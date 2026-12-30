module

public import LogRank.PrecisionRadix
public import LogRank.DoubleStrongRecoveryMeasure
public import LogRank.SlopeFitBudget

/-! Convert one quadratic recovery to a decrease of the integer price. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.QuadraticScale

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
open Slope
open Precision (Radix)
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K L : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000

open Grade.DoubleMark.Strong (tolerance)

def gain (a : ℕ) : ℕ := max 4 (8*a-18)

def raisePoints (k : ℕ) (c : ℝ) (z : X → Z → ℝ) : X → Z → ℝ :=
  c • ((2*(k:ℝ)) • (c^1002 • z))

theorem gain_pos (a : ℕ) : 4 ≤ gain a := le_max_left _ _

theorem gain_safe (ha₀ : 1 ≤ a) (ha : a ≤ 434) :
    4*gain a+1 ≤ (16*a-4)*4 ∧ (4*gain a+1)*128 ≤ (16*a-6)*255 := by
  unfold gain
  omega

variable (h : Settings p s B k c)
include h

theorem tolerance_price (hd : d+d+1 ≤ B) (ha₀ : 1 ≤ a) :
    4^(2*k)*tolerance d (1/(B:ℝ)^(16*a-4)) ≤ 1/(B:ℝ)^(16*a-6) := by
  have hb := b_pos h.toParameters.lo
  have hd' : (d:ℝ)+1 ≤ B := by exact_mod_cast (show d+1 ≤ B by omega)
  have hh : Real.sqrt ((d:ℝ)+1) ≤ B := by
    rw [Real.sqrt_le_iff]
    rw [sq]
    exact ⟨hb.le,hd'.trans (le_mul_of_one_le_right hb.le (b_one h.toParameters.lo))⟩
  have ht : (4:ℝ)^(2*k)*8 ≤ B := by
    rw [show (4:ℝ) = 2^2 by norm_num,show (8:ℝ)=2^3 by norm_num,← pow_mul,← pow_add]
    exact (pow_le_pow_right₀ (by norm_num) (by have := h.order;omega :
      2*(2*k)+3 ≤ 256*k)).trans h.price
  rw [Grade.DoubleMark.Strong.tolerance,← mul_assoc,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul ht hh (by positivity) hb.le)
    (by positivity : (0:ℝ) ≤ 1/(B:ℝ)^(16*a-4))).trans_eq
  rw [← sq,← mul_div_assoc,mul_one,div_eq_div_iff (by positivity) (by positivity),
    ← pow_add,one_mul,show 2+(16*a-6)=16*a-4 by omega]

theorem powers (hd : d+d+1 ≤ B) (ha₀ : 1 ≤ a) (ha : a ≤ 434) :
    (1/(B:ℝ)^(16*a-4))^4 ≤ 1/(B:ℝ)^(4*gain a+1) ∧
    (4^(2*k)*tolerance d (1/(B:ℝ)^(16*a-4)))^255 ≤ (1/(B:ℝ)^(4*gain a+1))^128 := by
  have hb := b_pos h.toParameters.lo
  obtain ⟨h₁,h₂⟩ := gain_safe ha₀ ha
  constructor
  · rw [div_pow,one_pow,← pow_mul]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (b_one h.toParameters.lo) h₁)
  apply (pow_le_pow_left₀ (by unfold Grade.DoubleMark.Strong.tolerance; positivity)
    (tolerance_price h hd ha₀) 255).trans
  rw [div_pow,div_pow,one_pow,one_pow,← pow_mul,← pow_mul]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_right₀ (b_one h.toParameters.lo) h₂)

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
  have hle : gain a ≤ m := by unfold gain; omega
  have he : (B:ℝ)^m = (B:ℝ)^(m-(gain a)) * (B:ℝ)^(gain a) := by
    rw [← pow_add,Nat.sub_add_cancel hle]
  apply le_trans (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [he,mul_pow,mul_assoc,mul_one_div,div_self (by positivity),mul_one]

end LogRank.QuadraticScale
