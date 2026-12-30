module

public import LogRank.RefineBase

/-! The split tolerance, damping and recovery use distinct powers of one parameter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend
variable {X Y Z V : Type} {d k m s B G K : ℕ}
set_option exponentiation.threshold 70000

namespace Fit

variable (h : Parameters k s B)
include h

theorem scale :
    2*(k:ℝ) ≤ (s:ℝ)^262 ∧ (2*(k:ℝ)/(s:ℝ)^262)^k ≤ 1/(B:ℝ)^260 := by
  have h₀ := b_pos h.two
  have h₁ := b_one h.two
  have hk : 2*(k:ℝ) ≤ s := by exact_mod_cast (show 2*k ≤ s by have := h.scale; omega)
  refine ⟨hk.trans (le_self_pow₀ h₁ (by decide)),?_⟩
  have ht : 2*(k:ℝ)/(s:ℝ)^262 ≤ 1/(s:ℝ)^260 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply (mul_le_mul_of_nonneg_right hk (by positivity)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ h₁ (by decide)
  apply (pow_le_pow_left₀ (by positivity) ht k).trans
  rw [h.power,Nat.cast_pow,div_pow,one_pow,← pow_mul,← pow_mul,Nat.mul_comm 260]

theorem tail (hd : d+d+1 ≤ B) :
    ((d+d:ℕ):ℝ)+1 ≤ (1/(B:ℝ)^260)^2 * (((s:ℝ)^132)^(2*k+1))^2 := by
  have h₀ := b_pos h.lo
  have h₁ := b_one h.lo
  have ht : (B:ℝ)^264 ≤ ((s:ℝ)^132)^(2*k+1) := by
    rw [h.power,Nat.cast_pow,← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (b_one h.two) (by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ht 2) (sq_nonneg _))
  apply le_trans (by exact_mod_cast hd : ((d+d:ℕ):ℝ)+1 ≤ B)
  rw [div_pow,one_pow,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),
    ← pow_mul,← pow_succ',← pow_mul]
  exact pow_le_pow_right₀ h₁ (by decide)

theorem price (hd : d+d+1 ≤ B) :
    (2 * (((2*k:ℕ):ℝ)+1))^(64*(2*k)) * ((d:ℝ)+1) * (1/(B:ℝ)^260) ≤
      (1/((↑(B^32):ℝ)^2))^2 := by
  have h₀ := b_pos h.lo
  have h₁ := b_one h.lo
  have ht : (2 * (((2*k:ℕ):ℝ)+1))^(64*(2*k)) ≤ (B:ℝ)^128 := by
    have hu : 2 * (((2*k:ℕ):ℝ)+1) ≤ s := by
      exact_mod_cast (show 2*(2*k+1) ≤ s by have := h.pos; have := h.scale; omega)
    rw [h.power,Nat.cast_pow,← pow_mul,show k*128 = 64*(2*k) by omega]
    exact pow_le_pow_left₀ (by positivity) hu _
  have hd' : (d:ℝ)+1 ≤ B := by exact_mod_cast (show d+1 ≤ B by omega)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul ht hd' (by positivity) (by positivity))
    (by positivity)).trans
  rw [← pow_succ,← mul_div_assoc,mul_one,Nat.cast_pow,div_pow,one_pow,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_mul,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ h₁ (by decide)

theorem short (hd : d+d+1 ≤ B) :
    normPrice d ^ 2 * slotCost (2*k) (B^17) ≤ (1/(B:ℝ)^260)^2 := by
  have h₀ := b_pos h.lo
  have h₁ := b_one h.lo
  have hn : normPrice d ≤ (B:ℝ)^2 := by
    apply (Grade.budget_norm (by have := h.small;omega : 3 ≤ B) hd).trans
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.lo) h₀.le
  have ht : (4:ℝ)^(2*k) ≤ B := by
    have hs : (4:ℝ)^2 ≤ s := by
      exact_mod_cast (show 4^2 ≤ s by have := h.pos; have := h.scale; omega)
    rw [h.power,Nat.cast_pow,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hs _
  rw [slotCost,inv_pow,← div_eq_mul_inv,← mul_div_assoc]
  apply (div_le_div_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (normPrice_pos d).le hn _) ht
      (by positivity) (by positivity)) (by positivity)).trans
  rw [div_pow,one_pow,Nat.cast_pow,Nat.cast_pow,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← pow_mul,← pow_succ,← pow_mul,← pow_add,← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ h₁ (by decide)

theorem correction_bound (g : X → Y → Bool) (hm : 10 ≤ m) (x : X) (y : Y) :
    |correction g (B^32) m x y| ≤ 1/(B:ℝ)^260 := by
  have hp := b_pos h.lo
  have ha : |2 * Paths.signed g x y| ≤ 2 := by
    cases he : g x y <;> norm_num [Paths.signed,he]
  rw [correction,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ (↑(B^32):ℝ)^m),
    Nat.cast_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_right
    (ha.trans (by exact_mod_cast h.lo : (2:ℝ) ≤ B)) (by positivity)).trans
  rw [← pow_succ',← pow_mul]
  exact pow_le_pow_right₀ (b_one h.lo) (by omega)

end Fit

end LogRank.Refine
