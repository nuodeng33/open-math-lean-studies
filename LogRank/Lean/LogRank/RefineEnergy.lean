module

public import LogRank.RefineRoom

/-! Separate the added coordinates from the dilation of old coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend
variable {X Y Z V I : Type} {a b c d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 70000

def radius (B s j : ℕ) : ℝ := (B:ℝ)^17442*((s:ℝ)^789)^j

namespace Parameters
variable (h : Parameters k s B)
include h

theorem charge (j : ℕ) :
    ((2*k:ℕ):ℝ)*(cutScale ((B^17)^16))^2 ≤ radius B s j := by
  have hl : 2*k ≤ B := (show 2*k ≤ s by have := h.scale;omega).trans h.param
  have hs : 1 ≤ s := by have := h.two;omega
  unfold radius
  apply le_trans _ (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hs : (1:ℝ) ≤ s))))
  have h₃ : (2:ℝ)^2 ≤ B := by exact_mod_cast (show 4 ≤ B by have := h.small;omega)
  rw [cutScale,mul_pow,Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_mul,← pow_mul]
  apply le_trans (mul_le_mul (Nat.cast_le.mpr hl)
    (mul_le_mul_of_nonneg_right h₃ (by positivity)) (by positivity) (by positivity))
  rw [← pow_succ',← pow_succ']
  exact pow_le_pow_right₀ (b_one h.lo) (by decide)

theorem factor : ((1+(2*(k:ℝ))⁻¹)^2)^(2*k)*2 ≤ s := by
  have ha : 32 ≤ s := by have := h.scale;have := h.pos;omega
  rw [← pow_mul,Nat.mul_comm 2 (2*k),pow_mul]
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (budget_beta h.pos) 2) (by norm_num : (0:ℝ) ≤ 2)).trans
  exact_mod_cast ha

theorem last : radius B s (45*k) ≤ (B:ℝ)^53000 := by
  have ht : ((s:ℝ)^789)^(45*k) = (B:ℝ)^35505 := by
    rw [h.power,Nat.cast_pow,← pow_mul,← pow_mul]
    congr 1
    omega
  rw [radius,ht,← pow_add]
  exact pow_le_pow_right₀ (b_one h.lo) (by decide)

end Parameters

end LogRank.Refine
