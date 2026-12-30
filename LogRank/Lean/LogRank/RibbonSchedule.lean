module

public import LogRank.RefineFit
public import LogRank.RefineEnergy
public import LogRank.RefineCount
public import LogRank.Ribbon

/-! A shorter sequence of passes under the smaller crossed contraction budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Ribbon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b c d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 18000

theorem reserve (h : Parameters k s B) (hk : 4 ≤ k) :
    2^(8192*(2*k+3)) ≤ (B^17)^16 := by
  have he := Nat.pow_le_pow_left (Nat.pow_le_pow_left h.seed 17) 16
  rw [← pow_mul,← pow_mul] at he
  exact (Nat.pow_le_pow_right (by decide) (by omega)).trans he

theorem support (h : Parameters k s B) (hr : r+1 ≤ B^(191*k)) : r+1 ≤ (B^17)^(12*k) := by
  rw [← pow_mul]
  exact hr.trans (Nat.pow_le_pow_right (by have := h.lo;omega) (by omega))

theorem initial (h : Parameters k s B) (hr : r+1 ≤ B^(191*k)) :
    2*√((r:ℝ)+1) ≤ ((↑(B^32):ℝ))^(3*k) := by
  have hp : 2 ≤ (B:ℝ) := by exact_mod_cast h.lo
  have hb : 4 ≤ (B:ℝ) := by exact_mod_cast (le_trans (by decide : 4 ≤ 32) h.small)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [Nat.cast_pow,mul_pow,sq_sqrt (by positivity),← pow_mul,← pow_mul]
  have hx : (r:ℝ)+1 ≤ (B:ℝ)^(191*k) := by exact_mod_cast hr
  have ht := mul_le_mul (by norm_num; exact_mod_cast hb : (2:ℝ)^2 ≤ B) hx (by positivity) (by positivity)
  rw [← pow_succ'] at ht
  exact ht.trans (pow_le_pow_right₀ (by linarith only [hp]) (by have := h.pos; omega))

theorem calls (h : Parameters k s B) : 2*k*(3*k) ≤ B :=
  le_trans (Nat.mul_le_mul_left _ (show 3*k ≤ 45*k by omega)) h.count

theorem length (h : Parameters k s B) : lastLength (3*k) k + lastLength (3*k) k + 1 ≤ B := by
  apply le_trans _ h.length
  rw [length_eq,length_eq]
  have he := Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by decide : 0 < 4)
    (show 3*k ≤ 45*k by omega))
  omega

end LogRank.Ribbon
