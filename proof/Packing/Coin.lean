module

public import Packing.Character

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open Finset
open scoped BigOperators ComplexConjugate

variable {w : ℂ} {H : ℕ}

def loss (w : ℂ) := 1 - ‖1+w‖/2

lemma loss_nonneg (hw : ‖w‖ = 1) : 0 ≤ loss w := by
  unfold loss
  have h := norm_add_le (1:ℂ) w
  rw [hw,norm_one] at h
  linarith only [h]

lemma deviation (hw : ‖w‖ = 1) : ‖w-1‖^2 ≤ 8*loss w := by
  have eq : ‖w-1‖^2 + ‖1+w‖^2 = 4 := by
    rw [add_comm (1:ℂ),←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,
      Complex.normSq_add,Complex.normSq_sub,Complex.normSq_eq_norm_sq,hw,Complex.normSq_one]
    ring
  unfold loss
  linarith only [eq,sq_nonneg (‖1+w‖-2)]

lemma deviation_pow (hw : ‖w‖ = 1) (k : ℕ) : ‖w^k-1‖ ≤ (k:ℝ)*‖w-1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,show w^k*w-1 = w^k*(w-1)+(w^k-1) by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_pow,hw,one_pow,one_mul,Nat.cast_succ]
    linarith only [ih]

lemma power_re (hw : ‖w‖ = 1) {k H : ℕ} (bound : k ≤ H) :
    1-4*(H:ℝ)^2*loss w ≤ (w^k).re := by
  have le : ‖w^k-1‖ ≤ (H:ℝ)*‖w-1‖ := (deviation_pow hw k).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (norm_nonneg _))
  have sq := pow_le_pow_left₀ (norm_nonneg _) le 2
  rw [mul_pow,←Complex.normSq_eq_norm_sq,Complex.normSq_sub,
    Complex.normSq_eq_norm_sq,norm_pow,hw,one_pow,Complex.normSq_one,map_one,mul_one] at sq
  linarith only [sq,mul_le_mul_of_nonneg_left (deviation hw) (sq_nonneg (H:ℝ))]

lemma real_to_square (z : ℂ) : 2*z.re-1 ≤ ‖z‖^2 := by
  have h := Complex.normSq_nonneg (z-1)
  rw [Complex.normSq_sub,Complex.normSq_eq_norm_sq,Complex.normSq_one,map_one,mul_one] at h
  linarith only [h]

lemma short_average [NeZero H] (hw : ‖w‖ = 1) :
    1-8*(H:ℝ)^2*loss w ≤ ‖𝔼 k : Fin H, w^k.val‖^2 := by
  have le : 1-4*(H:ℝ)^2*loss w ≤ 𝔼 k : Fin H, (w^k.val).re :=
    avg_ge fun k => power_re hw k.isLt.le
  apply le_trans _ (real_to_square _)
  rw [avg_re]
  linarith only [le]

end
end MultiplicationBudget.Packing
