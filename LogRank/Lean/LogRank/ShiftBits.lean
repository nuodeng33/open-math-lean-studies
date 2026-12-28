module

public import LogRank.ShiftDistance
public import Mathlib.Data.Nat.Choose.Sum

/-! The description length on a grid is a truncated binomial sum. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


def bits (k d : ℕ) := ∑ j ∈ range (d+1), k.choose j

theorem no_maps (d : ℕ) : bits 0 d = 1 := by
  rw [bits,sum_range_succ']
  simp

theorem no_changes (k : ℕ) : bits k 0 = 1 := by simp [bits]

theorem bit_step (k d : ℕ) : bits (k+1) (d+1) = bits k (d+1) + bits k d := by
  unfold bits
  rw [sum_range_succ',sum_range_succ' (fun j => k.choose j) (d+1)]
  simp only [Nat.choose_succ_succ,Nat.choose_zero_right,sum_add_distrib,Nat.succ_eq_add_one]
  omega

theorem bits_le (k d : ℕ) : bits k d ≤ (k+1)^d := by
  induction k generalizing d with
  | zero => simp [no_maps]
  | succ k ih =>
    cases d with
    | zero => simp [no_changes]
    | succ d =>
      rw [bit_step]
      apply (Nat.add_le_add (ih _) (ih _)).trans
      rw [pow_succ,pow_succ,← Nat.mul_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

end LogRank.Translates
