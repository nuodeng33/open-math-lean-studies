import AbTests
import Mathlib.Tactic.SplitIfs

namespace ArrowBudget

def cut (x : ℚ) : ℤ := if 1/2 < x then -2 else 0

def fine (s : Step) : ℤ := if degree s + flow cut s = 1 then 0 else 1

theorem local_eq (s : Step) : 1 = degree s + flow cut s + 2*fine s := by
  unfold fine degree flow cut
  split_ifs <;> first | decide | omega | linarith

theorem account (L : Table) :
    (L.length : ℤ) = mass L degree + mass L (flow cut) + 2*mass L fine := by
  induction L with
  | nil => simp
  | cons s L ih => simp only [mass_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
                   linarith [local_eq s]

theorem clean (L : Table) :
    0 ≤ mass L fine ∧ (mass L fine = 0 ↔ ∀ s ∈ L, fine s = 0) := by
  induction L with
  | nil => simp
  | cons s L ih =>
    have h : 0 ≤ fine s := by unfold fine; split <;> decide
    simp only [mass_cons, List.forall_mem_cons, ← ih.2]
    omega

variable {a b r : ℤ} {L : Table}

theorem price (h : Fits a b r L) : (L.length : ℤ) = 2*b - r + 2*mass L fine := by
  rw [account,h.2.1,test h]
  norm_num [goal,cut]
  ring

theorem lower (h : Fits a b r L) : 2*b - r ≤ (L.length : ℤ) := by
  rw [price h]
  linarith [(clean L).1]

end ArrowBudget
