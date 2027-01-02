import PoleRankSelect
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Tactic.Ring

namespace PoleRank

theorem catStep (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2*n + 1) * catalan n := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom,
    mul_left_comm (2 * (2 * n + 1))] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) h

def unitary (n : ℕ) := n.centralBinom * catalan n

theorem uStep (n : ℕ) :
    (n+1)*(n+2) * unitary (n+1) = 4*(2*n+1)^2 * unitary n := by
  unfold unitary
  rw [mul_mul_mul_comm, Nat.succ_mul_centralBinom_succ, catStep]
  ring

theorem sStep (n : ℕ) :
    (n+1)*(2*n+3) * catalan (2*(n+1)) = 2*(4*n+1)*(4*n+3) * catalan (2*n) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1)
  calc
    _ = (2*n+2) * (((2*n+1)+2) * catalan ((2*n+1)+1)) := by
      rw [show 2*(n+1) = (2*n+1)+1 by omega]
      ring
    _ = _ := by
      rw [catStep (2*n+1), mul_left_comm, catStep (2*n)]
      ring

theorem compareEven (n : ℕ) : unitary n ≤ catalan (2*n) := by
  induction n with
  | zero => simp [unitary]
  | succ n ih =>
    have h : 0 < (n+1)*(n+2)*(2*n+3) :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
    apply Nat.le_of_mul_le_mul_left _ h
    calc
      _ = (2*n+3) * ((n+1)*(n+2)*unitary (n+1)) := by ac_rfl
      _ = (2*n+3) * (4*(2*n+1)^2 * unitary n) := by rw [uStep n]
      _ ≤ (2*n+3) * (4*(2*n+1)^2 * catalan (2*n)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
      _ ≤ (2*n+3) * (4*(2*n+1)^2 * catalan (2*n)) +
          2*n*(8*n+7)*catalan (2*n) := Nat.le_add_right _ _
      _ = (n+2) * ((n+1)*(2*n+3) * catalan (2*(n+1))) := by
        rw [sStep]
        ring
      _ = _ := by ac_rfl

def uMoment (j : ℕ) : ℕ := if j = 2 * (j/2) then unitary (j/2) else 0

theorem compareMoment (j : ℕ) : uMoment j ≤ catalan j := by
  unfold uMoment
  split
  next e => exact (compareEven (j/2)).trans_eq (congrArg catalan e.symm)
  next => exact Nat.zero_le _

def count (l : ℕ) (weights moment : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range (l+1), weights j * moment j

theorem compareCount (l : ℕ) (weights : ℕ → ℕ) :
    count l weights uMoment ≤ count l weights catalan :=
  Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (compareMoment j)

end PoleRank
