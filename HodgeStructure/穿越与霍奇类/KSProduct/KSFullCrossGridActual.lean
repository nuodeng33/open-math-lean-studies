import KSFullCrossGridMixed

namespace KSCrossGrid
open CategoryTheory KSCocycleRows KSCarrier KSRectangular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSReceipt (Tables)
open KSCocycleRows (x y)
open KSOuter (Vertex)
open NineTable (Edge)
open scoped KSSite KSOctet

/-- The eightfold surface product has 64 vertex complexes. Each group of
eight admits the pure signed cancellation, and all 144 mixed squares cancel. -/
def realized (D : Tables) := squares (x (D false)) (y (D true))

theorem actual (D : Tables) : realized D :=
  complete _ _ (KSCocycleRows.first (D false)) (KSCocycleRows.second (D true))

theorem all : (∃ D : Tables, realized D) ∧ (∀ D, realized D) ∧
    Nat.card (Vertex × Vertex)=64 ∧ Nat.card (Edge × Edge)=144 ∧
    Nat.card ((Edge × Vertex) ⊕ (Vertex × Edge))=192 := by
  obtain ⟨D,_⟩ := KSLineage.all.1
  refine ⟨⟨D,actual D⟩,actual,?_,?_,?_⟩ <;>
    simp [Nat.card_eq_fintype_card,Vertex,Edge]

end
end KSCrossGrid