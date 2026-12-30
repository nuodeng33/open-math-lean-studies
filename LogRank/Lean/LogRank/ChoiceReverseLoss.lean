module

public import LogRank.ChoiceReverseTree

/-! Resistance grows up to the loss of the selector itself. The heights
below suffice because one recursion can replace a loss c by 4*c-1. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open LogRankConjecture JointAddress JointSelect
open scoped Classical
variable {X Y : Type} {s r b k j : ℕ}

/-- Number of steps used to reach a target log loss. -/
def rounds (b : ℕ) : ℕ := height b / 2

/-- Extra bits in the bound on the real Boolean rank. -/
def overhead (r b : ℕ) : ℕ := 3*rounds b*(height r+1)

theorem enough_rounds (b : ℕ) : b ≤ 3*4^rounds b + 1 := by
  have hh : height b ≤ 2*rounds b + 1 := by unfold rounds; omega
  have hp := (lt_two_height b).trans_le (Nat.pow_le_pow_right (by decide) hh)
  rw [pow_succ, pow_mul, show (2:ℕ)^2 = 4 by decide] at hp
  omega

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {f : X → Y → Bool}

theorem tower_resists (hs : 64 ≤ s) (hb : 1 ≤ b) (hm : Mixed f (b+8))
    (hk : k ≤ 2^(s-32)) (j : ℕ) :
    Resists (tower f s j) k (min b (3*4^j+1)) := by
  induction j with
  | zero => exact (leaf_resists hs hk).mono (min_le_right _ _)
  | succ j ih =>
    apply propagate (smaller hm (Nat.add_le_add_right (min_le_left _ _) _)) _ ih
    rw [pow_succ]
    omega

theorem tower_loss (hs : 64 ≤ s) (hb : 1 ≤ b) (hm : Mixed f (b+8))
    (hk : k ≤ 2^(s-32)) :
    Resists (tower f s (rounds b)) k b := by
  have h := tower_resists hs hb hm hk (rounds b)
  rwa [min_eq_left (enough_rounds b)] at h

theorem tower_example (hs : 64 ≤ s) (hr : (commMatrix f).rank ≤ r)
    (hb : 1 ≤ b) (hm : Mixed f (b+8)) :
    Example s (4*s+overhead r b) (4*s+4+3*rounds b*detCommComplexity f) (2^(s-32)) b :=
  ⟨Canopy X s (rounds b), Canopy Y s (rounds b), inferInstance, inferInstance,
    inferInstance, inferInstance, tower f s (rounds b),
    (tower_size (by omega : 1 ≤ s) f _).1, tower_rank (by omega) hr _,
    (tower_size (by omega : 1 ≤ s) f _).2.2, fun _ => tower_loss hs hb hm⟩

end LogRank.ChoiceTree
