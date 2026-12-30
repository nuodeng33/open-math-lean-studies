module

public import LogRank.RefineReserve

/-! Fit the rank and the initial Euclidean price in different powers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend
variable {X Y Z V I : Type} {a b c d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 70000

namespace Parameters
variable (h : Parameters k s B)
include h

theorem seed : 2^(96*k) ≤ B := by
  rw [h.power,pow_mul]
  exact Nat.pow_le_pow_left h.big _

theorem support : Reserve (B^17) (170*k) := by
  have hk := h.pos
  refine ⟨h.small.trans (Nat.le_self_pow (by decide) _),?_,?_⟩
  · have := h.scale
    exact (show 2*(170*k)+2 ≤ s by omega).trans
      (h.param.trans (Nat.le_self_pow (by decide) _))
  have hs := Nat.pow_le_pow_left (Nat.pow_le_pow_left h.seed 17) 16
  rw [← pow_mul,← pow_mul] at hs
  exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hs

theorem budget (hr : r+1 ≤ B^(2878*k)) :
    r+1 ≤ (B^17)^(170*k) := by
  rw [← pow_mul]
  exact hr.trans (Nat.pow_le_pow_right (by have := h.lo;omega) (by omega))

theorem width (hr : r+1 ≤ B^(2878*k)) : r+1 ≤ 2^(B^3) := by
  have he : 2878*k ≤ B := le_trans (by have := h.scale;omega) h.param
  exact width_to_cap h.lo he hr

theorem power_bound (hr : r+1 ≤ B^(2878*k)) :
    2*√((r:ℝ)+1) ≤ ((↑(B^32):ℝ))^(45*k) := by
  have hp : 2 ≤ (B:ℝ) := by exact_mod_cast h.lo
  have hb : 4 ≤ (B:ℝ) := by exact_mod_cast (le_trans (by decide : 4 ≤ 32) h.small)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [Nat.cast_pow,mul_pow,sq_sqrt (by positivity),← pow_mul,← pow_mul]
  have hx : (r:ℝ)+1 ≤ (B:ℝ)^(2878*k) := by exact_mod_cast hr
  have ht := mul_le_mul (by norm_num; exact_mod_cast hb : (2:ℝ)^2 ≤ B) hx (by positivity) (by positivity)
  rw [← pow_succ'] at ht
  exact ht.trans (pow_le_pow_right₀ (by linarith only [hp]) (by have := h.pos; omega))

end Parameters

end LogRank.Refine
