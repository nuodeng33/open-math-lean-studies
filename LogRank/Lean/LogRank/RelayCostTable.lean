module

public import LogRank.SlotTable

/-! The answers to independent copies of a Boolean table select the common word position. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank.RelayCost

abbrev Input (X : Type) (s d : ℕ) :=
  (Fin s → X) × (Fin (2^s) → Paths.Bits d)

def table {X Y : Type} (f : X → Y → Bool) (s d : ℕ)
    (z : (Fin s → Bool) ≃ Fin (2^s))
    (x : Input X s d) (y : Input Y s d) : Bool :=
  SlotTable.parity d (x.2 (z fun i => f (x.1 i) (y.1 i)))
    (y.2 (z fun i => f (x.1 i) (y.1 i)))

end LogRank.RelayCost
