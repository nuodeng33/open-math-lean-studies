module

public import LogRank.Basic

/-! Every rectangle of the prescribed size realizes either requested bit. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank.JointSelect

variable {X Y : Type} [Fintype X] [Fintype Y]

def Mixed (f : X → Y → Bool) (b : ℕ) : Prop :=
  ∀ (U : Finset X) (V : Finset Y), Fintype.card X ≤ 2^b * U.card →
    Fintype.card Y ≤ 2^b * V.card →
    ∀ t : Bool, ∃ x ∈ U, ∃ y ∈ V, f x y = t

end LogRank.JointSelect
