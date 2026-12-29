module

public import LogRank.SlotMenuCore

/-! The constant feature gives a policy at every width, even on empty inputs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.SlotMenu
open Matrix

def oneColumn (X : Type) : Matrix X Unit ℝ := Matrix.of fun _ _ => 1

theorem one_dot {X : Type} (x y : X) :
    oneColumn X x ⬝ᵥ oneColumn X y = 1 := by simp [dotProduct,oneColumn]

theorem one_rank (X : Type) (k : ℕ) : (oneColumn X).rank ≤ 2^k :=
  (rank_le_card_width _).trans (by simpa using Nat.one_le_pow k 2 (by decide))

instance policy_nonempty (X Y : Type) (k : ℕ) : Nonempty (Policy X Y k) :=
  ⟨{ I := Unit
     J := Unit
     P := oneColumn X
     Q := oneColumn Y
     unitP := fun x => one_dot x x
     unitQ := fun y => one_dot y y
     boundP := one_rank X k
     boundQ := one_rank Y k }⟩

end LogRank.SlotMenu
