module

public import LogRank.OrioleGain

/-! Use the power inequalities of a selected rate to undo the scale of the true signal. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v z₀ B C G K : ℕ}
    {f : X → Y → Bool} {c : ℝ}
open RillRun (grades slot charge updated grade_scaled grade_shift grade_enough slot_large grades_large)


open Grade.DoubleMark.Strong (tolerance)
namespace Plan

variable (h : Plan z₀ n p s B k c)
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
      2*(2*k)+3 ≤ 256*k)).trans h.pay
  rw [Grade.DoubleMark.Strong.tolerance,← mul_assoc,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul ht hh (by positivity) hb.le)
    (by positivity : (0:ℝ) ≤ 1/(B:ℝ)^(16*a-4))).trans_eq
  rw [← sq,← mul_div_assoc,mul_one,div_eq_div_iff (by positivity) (by positivity),
    ← pow_add,one_mul,show 2+(16*a-6)=16*a-4 by omega]

theorem powers (hd : d+d+1 ≤ B) (hr : Rate n a b) :
    (1/(B:ℝ)^(16*a-4))^4 ≤ 1/(B:ℝ)^(4*b+1) ∧
    (4^(2*k)*tolerance d (1/(B:ℝ)^(16*a-4)))^(2*n-1) ≤ (1/(B:ℝ)^(4*b+2))^n := by
  have hb := b_pos h.toParameters.lo
  obtain ⟨ha₀,_,_,h₁,h₂⟩ := hr
  constructor
  · rw [div_pow,one_pow,← pow_mul]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (b_one h.toParameters.lo) h₁)
  apply (pow_le_pow_left₀ (by unfold Grade.DoubleMark.Strong.tolerance; positivity)
    (tolerance_price h hd ha₀) (2*n-1)).trans
  rw [div_pow,div_pow,one_pow,one_pow,← pow_mul,← pow_mul]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_right₀ (b_one h.toParameters.lo) h₂)

theorem reserve (b : ℕ) :
    (2:ℝ)^(85*(2*k)) * (1/(B:ℝ)^(4*b+2)) ≤ 1/(B:ℝ)^(4*b+1) := by
  have hb := b_pos h.toParameters.lo
  have hh := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 85*(2*k) ≤ 256*k by omega)).trans h.pay
  apply (mul_le_mul_of_nonneg_right hh (by positivity :
    0 ≤ 1/(B:ℝ)^(4*b+2))).trans_eq
  rw [pow_succ (B:ℝ) (4*b+1)]
  field_simp

theorem price_gain (b : ℕ) :
    (2:ℝ)^(128*(2*k)) * (1/(B:ℝ)^(4*b+1)) ≤ (1/((B:ℝ)^b)^2)^2 := by
  have hb := b_pos h.toParameters.lo
  rw [show 128*(2*k) = 256*k by omega]
  apply (mul_le_mul_of_nonneg_right h.pay (by positivity :
    (0:ℝ) ≤ 1/(B:ℝ)^(4*b+1))).trans_eq
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_eq_div_iff (by positivity) (by positivity),
    one_mul,← pow_mul,← pow_mul,← pow_succ',show b*(2*2)+1=4*b+1 by omega]

theorem unscale (hr : Rate n a b) {x : ℝ} (hma : 16*a ≤ m+3) (hx : x ≤ 1/((B:ℝ)^b)^2) :
    ((B:ℝ)^m)^2*x ≤ ((B:ℝ)^(m-b))^2 := by
  have hp := b_pos h.toParameters.lo
  obtain ⟨ha,_,hba,_⟩ := hr
  have hle : b ≤ m := by omega
  have he : (B:ℝ)^m = (B:ℝ)^(m-b) * (B:ℝ)^b := by
    rw [← pow_add,Nat.sub_add_cancel hle]
  apply le_trans (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [he,mul_pow,mul_assoc,mul_one_div,div_self (by positivity),mul_one]

end Plan

end LogRank.Oriole
