module

public import LogRank.Basic

/-! A shared branch is selected by three independent copies of the
first table. The answer is the second table on that branch. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank.ChoiceTree

abbrev Branch := Fin 3 → Bool

abbrev Input (X A : Type) := (Fin 3 → X) × (Branch → A)

def gate {X Y A B : Type} (f : X → Y → Bool) (g : A → B → Bool)
    (x : Input X A) (y : Input Y B) : Bool :=
  g (x.2 (fun i => f (x.1 i) (y.1 i))) (y.2 (fun i => f (x.1 i) (y.1 i)))

end LogRank.ChoiceTree
