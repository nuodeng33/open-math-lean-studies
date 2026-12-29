module

public import LogRank.SlotMenuJoinPair

/-! A finite menu has one simultaneous policy with additive bit budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMenu

open Finset Matrix
open scoped Classical
variable {X Y : Type} {j k : ℕ}

private def blank (X Y : Type) (n : ℕ) : Policy X Y n where
  I := Unit
  J := Unit
  P := Matrix.of fun _ _ => 1
  Q := Matrix.of fun _ _ => 1
  unitP _ := by simp [dotProduct]
  unitQ _ := by simp [dotProduct]
  boundP := (rank_le_card_width _).trans (by rw [Fintype.card_unit]; exact Nat.one_le_pow _ _ (by decide))
  boundQ := (rank_le_card_width _).trans (by rw [Fintype.card_unit]; exact Nat.one_le_pow _ _ (by decide))

theorem join [Fintype X] [Fintype Y] (C : Finset (Policy X Y k)) (hj : C.card ≤ j) :
    ∃ U : Policy X Y (j*k), ∀ h ∈ C, ∀ t : ℝ, attainable t h ⊆ attainable t U := by
  induction C using Finset.induction_on generalizing j with
  | empty => exact ⟨blank X Y _,by simp⟩
  | @insert a C ha ih =>
    rw [card_insert_of_notMem ha] at hj
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨b,hb⟩ := ih (Nat.le_of_succ_le_succ hj)
      rw [Nat.succ_mul]
      refine ⟨b.combine a,?_⟩
      intro h hh t
      rcases mem_insert.mp hh with rfl|hc
      · exact b.combine_right _ t
      exact (hb h hc t).trans (b.combine_left a t)

end LogRank.SlotMenu
