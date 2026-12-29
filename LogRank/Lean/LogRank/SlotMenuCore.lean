module

public import LogRank.SlotDualCore
public import LogRank.Menu

/-! The strategies are arbitrary finite real masks. Each target asks for one pair of coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMenu

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StructureCompetition SlotMove
variable {D T : Type} {s t ε Γ : ℝ} {j : ℕ}

/-- A single choice of row and column features, with arbitrary ambient
dimensions. Only the ranks count towards the common bit budget. -/
structure Policy (X Y : Type) (k : ℕ) where
  I : Type
  J : Type
  [rows : Fintype I]
  [cols : Fintype J]
  P : Matrix X I ℝ
  Q : Matrix Y J ℝ
  unitP : ∀ x, P x ⬝ᵥ P x = 1
  unitQ : ∀ y, Q y ⬝ᵥ Q y = 1
  boundP : P.rank ≤ 2^k
  boundQ : Q.rank ≤ 2^k

attribute [instance] Policy.rows Policy.cols

def attainable (t : ℝ) (h : Policy X Y k) : Set (X → Y → ℝ) :=
  {F | PairBlock.Lift F h.P h.Q t}

def query (G : D → D → ℝ) (p q : Fin m) : Words m D → Words m D → ℝ :=
  fun u v => G (u q) (v p)

def goals (G : D → D → ℝ) (m : ℕ) : Set (Words m D → Words m D → ℝ) :=
  Set.range fun z : Fin m × Fin m => query G z.1 z.2

end LogRank.SlotMenu
