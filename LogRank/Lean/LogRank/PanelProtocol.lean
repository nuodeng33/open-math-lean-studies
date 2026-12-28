module

public import LogRank.PanelFlags

/-! The rank excess over the individual panel cap halves each
round. The protocol stops as soon as full rank is at most the cap.
The rank-one case includes the familiar one-color cover bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Panels

open Finset LogRankConjecture
variable {X Y I Z : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h s t : ℕ}

variable [Fintype X] [Fintype Y]

theorem Family.rounds (p : Family f b m k) (hh : m ≤ 2^h)
    (hr : (bitMatrix f).rank < k+2^n) :
    Computes f ((h+2)*n+(k+1)) := by
  induction n generalizing X Y with
  | zero =>
    rw [mul_zero,zero_add]
    exact (computes_rank_succ f).weaken (Nat.add_le_add_right (by simpa using hr) 1)
  | succ n ih =>
    have hu : ((bitMatrix f).rank+k)/2 < k+2^n := by rw [pow_succ] at hr;omega
    rw [Nat.mul_succ, Nat.add_comm _ (h+2), Nat.add_assoc]
    apply p.split.step hh
    · exact fun A hA => ih (p.pull (Subtype.val : ↥A → X) id) (lt_of_le_of_lt hA hu)
    exact fun B hB => ih (p.swap.pull (Subtype.val : ↥B → Y) id) (lt_of_le_of_lt hB hu)

theorem Family.protocol (p : Family f b m k) (hh : m ≤ 2^h) :
    Computes f ((h+2)*height (bitMatrix f).rank + (k+1)) :=
  p.rounds hh ((lt_two_height _).trans_le (Nat.le_add_left _ _))

theorem one_cover (c : Covers f b (2^h)) :
    Computes f ((h+2)*height (bitMatrix f).rank + 2) := by
  have hu : b.toNat+1 ≤ 2 := by cases b <;> decide
  exact ((of_cover c).protocol le_rfl).weaken (Nat.add_le_add_left hu _)

end LogRank.Panels
